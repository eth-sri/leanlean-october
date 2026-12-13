/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.GMC.Assembly.CutoffCauchy
public import DOZZ.GMC.Construction.AdmissibleCircleFiniteMass
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence

@[expose] public noncomputable section

section

/-! The cutoff `L¹` Cauchy estimate over compact charge sets for signed Borel tests in real form, and the pointwise algebra of cutoff integrals in the test. -/

/-! ### Uniformity over compact charge sets

The cutoff `L¹` Cauchy estimate, uniformly over a compact set of charges in `(0, 2)` and over
signed bounded Borel tests supported in a compact chart.

Each charge has a neighbourhood with uniform barrier parameters; finitely many cover a compact
charge set. Signed tests split into positive and negative parts. -/

open MeasureTheory _root_.ProbabilityTheory Filter Topology _root_.Set
open scoped _root_.ENNReal _root_.NNReal

namespace DOZZ.Assembly

open DOZZ.Proofs

/-- Every subcritical charge has a closed neighbourhood with common barrier parameters. -/
theorem exists_local_barrier_parameters (γ₀ : ℝ) (hγ₀ : 0 < γ₀) (hγ₀2 : γ₀ < 2) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ a η κ : ℝ, 0 < γ₀ - δ ∧ γ₀ + δ < a ∧ a < 2 * (γ₀ - δ) ∧
      0 < η ∧ η < 1 ∧ 0 < κ ∧ κ < 2 ∧
      ∀ g ∈ Icc (γ₀ - δ) (γ₀ + δ),
        g ^ 2 - ((1 - η) ^ 2 * (2 * g - a) ^ 2 / (2 * (1 + η))) ≤ κ := by
  obtain ⟨a, κ, η, hγa, ha2, hκ, hκ2, hη, hη1, hexp⟩ :=
    exists_fixed_charge_robust_barrier_parameters γ₀ hγ₀ hγ₀2
  set κ' : ℝ := (κ + 2) / 2 with hκ'def
  let φ : ℝ → ℝ := fun g => g ^ 2 - ((1 - η) ^ 2 * (2 * g - a) ^ 2 / (2 * (1 + η)))
  have hφ : Continuous φ := by fun_prop
  let V := {g | 0 < g} ∩ {g | g < a} ∩ {g | a < 2 * g} ∩ {g | φ g < κ'}
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp ((((isOpen_lt continuous_const continuous_id).inter
    (isOpen_lt continuous_id continuous_const)).inter
    (isOpen_lt continuous_const (continuous_const.mul continuous_id))).inter
    (isOpen_lt hφ continuous_const)) γ₀ ⟨⟨⟨hγ₀, hγa⟩, ha2⟩, lt_of_le_of_lt hexp (by linarith)⟩
  have hmem (g : ℝ) (hg : g ∈ Icc (γ₀ - ε / 2) (γ₀ + ε / 2)) : g ∈ V := by
    apply hball
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hg.1, hg.2]
  have hlo := hmem _ ⟨le_rfl, by linarith⟩
  refine ⟨ε / 2, half_pos hε, a, η, κ', hlo.1.1.1, (hmem _ ⟨by linarith, le_rfl⟩).1.1.2, hlo.1.2, hη, hη1,
    by linarith, by linarith, fun g hg => (hmem g hg).2.le⟩

/-- Full cutoff masses of tests with values in `[0, L]` are uniformly Cauchy in `L¹(P)` over a
compact set of subcritical charges. -/
theorem chartMass_L1_uniform_cauchy
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (U : Set ℂ) (dens : ℂ → ℝ) (ε₀ : ℝ)
    (Y : Ω → ℝ → ℂ → ℝ)
    (hY : IsAdmissibleLogRegularization P U dens ε₀ Y)
    (K : Set ℂ) (hK : IsCompact K) (hKU : K ⊆ U)
    (I : Set ℝ) (hI : IsCompact I) (hI2 : I ⊆ Ioo 0 2)
    (L : ℝ) (hL : 0 ≤ L) (ε : ℝ) (hε : 0 < ε) :
    ∃ R : ℝ, ∀ r s : ℝ, R ≤ r → R ≤ s → ∀ g ∈ I, ∀ f : ℂ → ℝ, Measurable f →
      (∀ x, 0 ≤ f x) → (∀ x, f x ≤ L) →
      ∫⁻ ω, ennDist (chartMass P U dens K Y g r f ω) (chartMass P U dens K Y g s f ω) ∂P <
        ENNReal.ofReal ε := by
  classical
  have hloc : ∀ γ₀ : I, ∃ δ : ℝ, 0 < δ ∧ ∃ a η κ : ℝ, 0 < γ₀ - δ ∧
      γ₀ + δ < a ∧ a < 2 * (γ₀ - δ) ∧ 0 < η ∧ η < 1 ∧ 0 < κ ∧ κ < 2 ∧
      ∀ g ∈ Icc (γ₀ - δ) (γ₀ + δ),
        g ^ 2 - ((1 - η) ^ 2 * (2 * g - a) ^ 2 / (2 * (1 + η))) ≤ κ :=
    fun γ₀ => exists_local_barrier_parameters γ₀ (hI2 γ₀.2).1 (hI2 γ₀.2).2
  choose δ hδ a η κ hlo hhi ha2 hη hη1 hκ hκ2 hexp using hloc
  have hR : ∀ γ₀ : I, ∃ R : ℝ, ∀ r s : ℝ, R ≤ r → R ≤ s →
      ∀ g ∈ Icc ((γ₀ : ℝ) - δ γ₀) ((γ₀ : ℝ) + δ γ₀), ∀ f : ℂ → ℝ, Measurable f →
      (∀ x, 0 ≤ f x) → (∀ x, f x ≤ L) →
      ∫⁻ ω, ennDist (chartMass P U dens K Y g r f ω) (chartMass P U dens K Y g s f ω) ∂P <
        ENNReal.ofReal ε := fun γ₀ =>
    chartMass_L1_uniform_cauchy_interval P U dens ε₀ Y hY K hK hKU _ _ (a γ₀) (η γ₀) (κ γ₀)
      (hlo γ₀) (by linarith [hδ γ₀]) (hhi γ₀) (ha2 γ₀) (hη γ₀) (hη1 γ₀) (hκ γ₀) (hκ2 γ₀)
      (hexp γ₀) L hL ε hε
  choose R hR using hR
  obtain ⟨t, ht⟩ := hI.elim_finite_subcover
    (fun γ₀ => Ioo (γ₀ - δ γ₀) (γ₀ + δ γ₀)) (fun _ => isOpen_Ioo)
    (fun g hg => Set.mem_iUnion.mpr ⟨⟨g, hg⟩, by
      grind⟩)
  refine ⟨∑ i ∈ t, |R i|, ?_⟩
  intro r s hr hs g hg f hf hf0 hfL
  obtain ⟨i, hi, hgi⟩ := Set.mem_iUnion₂.mp (ht hg)
  have hRi :=
    (le_abs_self _).trans (Finset.single_le_sum (fun j _ => abs_nonneg (R j)) hi)
  exact hR i r s (hRi.trans hr) (hRi.trans hs) g ⟨hgi.1.le, hgi.2.le⟩ f hf hf0 hfL

end DOZZ.Assembly

/-! ### Real cutoff integrals of signed tests

Real cutoff test integrals of signed bounded Borel tests are uniformly Cauchy in `L¹`.

The real cutoff integral of a nonnegative test supported in the chart is the real part of the
extended chart mass; a signed test splits into positive and negative parts, which are integrable
almost surely because the expected chart mass is finite. -/

open MeasureTheory _root_.ProbabilityTheory Filter Topology _root_.Set
open scoped _root_.ENNReal _root_.NNReal

namespace DOZZ.Assembly

open DOZZ.Proofs

/-- The real cutoff test integral of an admissible regularization against a real test. -/
def admissibleCutoffIntegral {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (U : Set ℂ) (dens : ℂ → ℝ) (Y : Ω → ℝ → ℂ → ℝ) (g r : ℝ) (f : ℂ → ℝ) (ω : Ω) : ℝ :=
  ∫ x, f x * Real.exp (g * Y ω (Real.exp (-r)) x - g ^ 2 / 2 *
    ∫ ω', Y ω' (Real.exp (-r)) x ^ 2 ∂P) ∂logRegularizationReference U dens

/-- The Wick exponential in the cutoff integrand is the admissible Wick weight. -/
theorem ofReal_exp_eq_admissibleLogWickWeight
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (Y : Ω → ℝ → ℂ → ℝ) (g ε : ℝ) (x : ℂ)
    (ω : Ω) :
    ENNReal.ofReal (Real.exp (g * Y ω ε x - g ^ 2 / 2 * ∫ ω', Y ω' ε x ^ 2 ∂P)) =
      admissibleLogWickWeight P Y g ε x ω := by
  unfold admissibleLogWickWeight gaussianVariance gaussianCovariance
  simp [pow_two]

/-- The cutoff integrand is measurable in the point. -/
theorem admissibleCutoff_integrand_measurable
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (U : Set ℂ) (dens : ℂ → ℝ) (ε₀ : ℝ)
    (Y : Ω → ℝ → ℂ → ℝ)
    (hY : IsAdmissibleLogRegularization P U dens ε₀ Y) (g r : ℝ) (f : ℂ → ℝ)
    (hf : Measurable f) (ω : Ω) :
    Measurable (fun x => f x * Real.exp (g * Y ω (Real.exp (-r)) x - g ^ 2 / 2 *
      ∫ ω', Y ω' (Real.exp (-r)) x ^ 2 ∂P)) := by
  have hv := admissibleLogRegularization_variance_measurable P U dens ε₀ Y hY (Real.exp (-r))
  have hv' : Measurable (fun x => ∫ ω', Y ω' (Real.exp (-r)) x ^ 2 ∂P) := by
    have heq : (fun x => ∫ ω', Y ω' (Real.exp (-r)) x ^ 2 ∂P) =
        fun x => gaussianVariance P (fun ω => Y ω (Real.exp (-r)) x) := by
      funext x
      unfold gaussianVariance gaussianCovariance
      simp only [pow_two]
    exact heq ▸ hv
  have hfield : Measurable (Y ω (Real.exp (-r))) :=
    (hY.measurableAtScale (Real.exp (-r))).comp (measurable_const.prodMk measurable_id)
  fun_prop

/-- For a nonnegative test vanishing off the chart, the extended cutoff integral is the chart
mass. -/
theorem lintegral_cutoff_integrand_eq_chartMass
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (U : Set ℂ) (dens : ℂ → ℝ)
    (Y : Ω → ℝ → ℂ → ℝ) (K : Set ℂ) (g r : ℝ) (f : ℂ → ℝ)
    (hf0 : ∀ x, 0 ≤ f x) (hfK : ∀ x ∉ K, f x = 0) (ω : Ω) :
    ∫⁻ x, ENNReal.ofReal (f x * Real.exp (g * Y ω (Real.exp (-r)) x - g ^ 2 / 2 *
        ∫ ω', Y ω' (Real.exp (-r)) x ^ 2 ∂P)) ∂logRegularizationReference U dens =
      chartMass P U dens K Y g r f ω := by
  rw [← setLIntegral_eq_of_support_subset (s := K)]
  · apply lintegral_congr
    intro x
    rw [ENNReal.ofReal_mul (hf0 x), ofReal_exp_eq_admissibleLogWickWeight,
      Set.indicator_of_mem (Set.mem_univ _), mul_one]
  · intro x hx
    by_contra hxK
    exact hx (by simp [hfK x hxK])

/-- For a nonnegative test vanishing off the chart, the real cutoff integral is the real part of
the chart mass. -/
theorem admissibleCutoffIntegral_eq_toReal_chartMass
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (U : Set ℂ) (dens : ℂ → ℝ) (ε₀ : ℝ)
    (Y : Ω → ℝ → ℂ → ℝ)
    (hY : IsAdmissibleLogRegularization P U dens ε₀ Y) (K : Set ℂ) (g r : ℝ) (f : ℂ → ℝ)
    (hf : Measurable f) (hf0 : ∀ x, 0 ≤ f x) (hfK : ∀ x ∉ K, f x = 0) (ω : Ω) :
    admissibleCutoffIntegral P U dens Y g r f ω = (chartMass P U dens K Y g r f ω).toReal := by
  unfold admissibleCutoffIntegral
  rw [integral_eq_lintegral_of_nonneg_ae
    (ae_of_all _ fun x => mul_nonneg (hf0 x) (Real.exp_pos _).le)
    (admissibleCutoff_integrand_measurable P U dens ε₀ Y hY g r f hf ω).aestronglyMeasurable,
    lintegral_cutoff_integrand_eq_chartMass P U dens Y K g r f hf0 hfK ω]

/-- The admissible Wick weight has expectation one at every admissible cutoff. -/
theorem lintegral_admissibleLogWickWeight
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (U : Set ℂ) (dens : ℂ → ℝ) (ε₀ : ℝ)
    (Y : Ω → ℝ → ℂ → ℝ)
    (hY : IsAdmissibleLogRegularization P U dens ε₀ Y) (g ε : ℝ) (hε : 0 < ε)
    (hεcut : ε ≤ ε₀) (x : ℂ) :
    ∫⁻ ω, admissibleLogWickWeight P Y g ε x ω ∂P = 1 := by
  /- A selected admissible Wick weight has extended expectation one at every allowed cutoff. -/
  have h : ∫⁻ ω, admissibleLogWickWeight P (if true then Y else Y) g ε x ω ∂P = 1 := by
    let q : Fin 1 → ℝ × ℂ := fun _ => (ε, x)
    let V : Ω → Fin 1 → ℝ := fun ω _ => (if true then Y else Y) ω ε x
    have hq : ∀ i, 0 < (q i).1 ∧ (q i).1 ≤ min ε₀ ε₀ := by
      intro i
      exact ⟨hε, (by simpa using hεcut)⟩
    have hV : IsCenteredJointlyGaussian P V := by
      cases true with
      | false => exact hY.gaussian 1 q (by
        intro i
        exact ⟨(hq i).1, le_trans (hq i).2 (min_le_right _ _)⟩)
      | true => apply hY.gaussian 1 q
                intro i
                exact ⟨(hq i).1, le_trans (hq i).2 (min_le_left _ _)⟩
    have hwick := wick_exponential_lintegral_expectation P V hV 0 g
    assumption
  assumption

/-- The expected chart mass of a test with values in `[0, L]` is at most `L` times the reference
mass of the chart. -/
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
  rw [lintegral_lintegral_swap (wickEventMass_integrand_measurable P U dens ε₀ Y hY g r Set.univ
    MeasurableSet.univ f hf).aemeasurable]
  refine le_of_le_of_eq (b := ∫⁻ _, ENNReal.ofReal L ∂(logRegularizationReference U dens).restrict K) ?_ ?_
  · refine le_of_eq_of_le ?_ (lintegral_mono fun x => ENNReal.ofReal_le_ofReal (hfL x))
    apply lintegral_congr
    intro x
    simp only [Set.indicator_univ, mul_one]
    rw [lintegral_const_mul _ (admissibleLogWickWeight_measurable_sample P U dens ε₀ Y hY g _
      x), lintegral_admissibleLogWickWeight P U dens ε₀ Y hY g _ (Real.exp_pos _) hr x,
      mul_one]
  simp

/-- The real distance of two real parts is at most the symmetric extended difference. -/
theorem ofReal_abs_toReal_sub_le_ennDist (x y : ℝ≥0∞) :
    ENNReal.ofReal |x.toReal - y.toReal| ≤ ennDist x y := by
  by_cases hx : x = ⊤
  · subst hx
    by_cases hy : y = ⊤
    · subst hy; simp
    · simp [ennDist, ENNReal.top_sub hy]
  by_cases hy : y = ⊤
  · subst hy; simp [ennDist, ENNReal.top_sub hx]
  rw [ennDist_eq_ofReal_abs hx hy]

/-- A signed test vanishing off the chart has an almost surely integrable cutoff integrand. -/
theorem admissibleCutoff_integrand_integrable_ae
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (U : Set ℂ) (dens : ℂ → ℝ) (ε₀ : ℝ)
    (Y : Ω → ℝ → ℂ → ℝ)
    (hY : IsAdmissibleLogRegularization P U dens ε₀ Y)
    (K : Set ℂ) (hK : IsCompact K) (hKU : K ⊆ U) (g r : ℝ) (hr : Real.exp (-r) ≤ ε₀)
    (L : ℝ) (f : ℂ → ℝ) (hf : Measurable f) (hfL : ∀ x, |f x| ≤ L)
    (hfK : ∀ x ∉ K, f x = 0) :
    ∀ᵐ ω ∂P, Integrable (fun x => f x * Real.exp (g * Y ω (Real.exp (-r)) x - g ^ 2 / 2 *
      ∫ ω', Y ω' (Real.exp (-r)) x ^ 2 ∂P)) (logRegularizationReference U dens) := by
  have habs := continuous_abs.measurable.comp hf
  filter_upwards [(ae_lt_top (wickEventMass_measurable P U dens ε₀ Y hY _ g r Set.univ MeasurableSet.univ _ habs) (ne_top_of_le_ne_top
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (admissible_logRegularization_reference_measure_ne_top P U dens ε₀ Y hY K hK hKU)) (lintegral_chartMass_le P U dens ε₀ Y hY K g r hr L (fun x => |f x|) habs hfL)))] with ω hω
  refine ⟨(admissibleCutoff_integrand_measurable P U dens ε₀ Y hY g r f hf ω).aestronglyMeasurable,
    ?_⟩
  unfold HasFiniteIntegral
  conv_lhs => rhs; ext x; rw [← ofReal_norm, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  rw [lintegral_cutoff_integrand_eq_chartMass P U dens Y K g r _ (fun x => abs_nonneg _)
    (fun x hx => by rw [hfK x hx, abs_zero]) ω]
  exact hω

/-- Real cutoff integrals of signed tests bounded by `L` and supported in a compact chart are
uniformly Cauchy in `L¹(P)` over a compact set of subcritical charges. -/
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
  set L' := max L 0 with hL'def
  have hL' : 0 ≤ L' := le_max_right _ _
  obtain ⟨R₁, hR₁⟩ := chartMass_L1_uniform_cauchy P U dens ε₀ Y hY K hK hKU I hI hI2 L' hL'
    (ε / 2) (by linarith)
  refine ⟨max R₁ (-Real.log ε₀), ?_⟩
  intro r s hr hs g hg f hf hfL hfK
  have hcut (t : ℝ) (ht : max R₁ (-Real.log ε₀) ≤ t) : Real.exp (-t) ≤ ε₀ := by
    have h1 := le_trans (le_max_right _ _) ht
    exact le_of_le_of_eq (Real.exp_le_exp.mpr (by linarith)) (Real.exp_log hY.cutoffPositive)
  let fp : ℂ → ℝ := fun x => max (f x) 0
  let fm : ℂ → ℝ := fun x => max (-f x) 0
  have hfp : Measurable fp := hf.max measurable_const
  have hfm : Measurable fm := hf.neg.max measurable_const
  have hfp0 : ∀ x, 0 ≤ fp x := fun x => le_max_right _ _
  have hfm0 : ∀ x, 0 ≤ fm x := fun x => le_max_right _ _
  have hfpL : ∀ x, fp x ≤ L' := fun x =>
    max_le_max ((le_abs_self _).trans (hfL x)) le_rfl
  have hfmL : ∀ x, fm x ≤ L' := fun x =>
    max_le_max ((neg_le_abs _).trans (hfL x)) le_rfl
  have hfpK : ∀ x ∉ K, fp x = 0 := fun x hx => by simp [fp, hfK x hx]
  have hfmK : ∀ x ∉ K, fm x = 0 := fun x hx => by simp [fm, hfK x hx]
  have hsplit (x : ℂ) : f x = fp x - fm x := by
    simp only [fp, fm]
    rcases le_total 0 (f x) with h | h
    · simp
    · simp
  have hdecomp (t : ℝ) (ht : max R₁ (-Real.log ε₀) ≤ t) : ∀ᵐ ω ∂P,
      admissibleCutoffIntegral P U dens Y g t f ω =
        (chartMass P U dens K Y g t fp ω).toReal - (chartMass P U dens K Y g t fm ω).toReal := by
    have hfabs : ∀ x, |f x| ≤ L' := fun x => (hfL x).trans (le_max_left _ _)
    have hpInt := admissibleCutoff_integrand_integrable_ae P U dens ε₀ Y hY K hK hKU g t (hcut t ht)
      L' fp hfp (fun x => by rw [abs_of_nonneg (hfp0 x)]; exact hfpL x) hfpK
    have hmInt := admissibleCutoff_integrand_integrable_ae P U dens ε₀ Y hY K hK hKU g t (hcut t ht)
      L' fm hfm (fun x => by rw [abs_of_nonneg (hfm0 x)]; exact hfmL x) hfmK
    have _ := hfabs
    filter_upwards [hpInt, hmInt] with ω hp hm
    rw [← admissibleCutoffIntegral_eq_toReal_chartMass P U dens ε₀ Y hY K g t fp hfp hfp0 hfpK ω,
      ← admissibleCutoffIntegral_eq_toReal_chartMass P U dens ε₀ Y hY K g t fm hfm hfm0 hfmK ω]
    unfold admissibleCutoffIntegral
    rw [← integral_sub hp hm]
    apply integral_congr_ae
    filter_upwards [] with x
    rw [hsplit x]
    ring
  have hptwise : ∀ᵐ ω ∂P, ENNReal.ofReal |admissibleCutoffIntegral P U dens Y g r f ω -
      admissibleCutoffIntegral P U dens Y g s f ω| ≤
      ennDist (chartMass P U dens K Y g r fp ω) (chartMass P U dens K Y g s fp ω) +
        ennDist (chartMass P U dens K Y g r fm ω) (chartMass P U dens K Y g s fm ω) := by
    filter_upwards [hdecomp r hr, hdecomp s hs] with ω hrω hsω
    rw [hrω, hsω]
    set a := (chartMass P U dens K Y g r fp ω).toReal
    set b := (chartMass P U dens K Y g r fm ω).toReal
    set c := (chartMass P U dens K Y g s fp ω).toReal
    set d := (chartMass P U dens K Y g s fm ω).toReal
    refine le_trans ?_ (add_le_add (ofReal_abs_toReal_sub_le_ennDist _ _)
      (ofReal_abs_toReal_sub_le_ennDist _ _))
    rw [← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    grind
  have hR₁r := le_trans (le_max_left _ _) hr
  have hR₁s := le_trans (le_max_left _ _) hs
  have hmp (t : ℝ) : Measurable (chartMass P U dens K Y g t fp) :=
    wickEventMass_measurable P U dens ε₀ Y hY _ g t Set.univ MeasurableSet.univ fp hfp
  refine lt_of_le_of_lt (lintegral_mono_ae hptwise) ?_
  rw [lintegral_add_left (ennDist_measurable (hmp r) (hmp s)) _]
  refine lt_of_lt_of_eq (ENNReal.add_lt_add (hR₁ r s hR₁r hR₁s g hg fp hfp hfp0 hfpL)
    (hR₁ r s hR₁r hR₁s g hg fm hfm hfm0 hfmL)) ?_
  rw [← ENNReal.ofReal_add (by linarith) (by linarith)]
  congr 1
  ring

end DOZZ.Assembly

/-! ### Algebra in the test

Pointwise algebra of admissible cutoff integrals in the test.

For a sample whose cutoff mass of the indicator of a compact chart is finite, cutoff integrals of
bounded Borel tests supported in that chart are integrable, linear and monotone in the test. -/

open MeasureTheory _root_.ProbabilityTheory Filter Topology _root_.Set
open scoped _root_.ENNReal _root_.NNReal

namespace DOZZ.Assembly

open DOZZ.Proofs

/-- The cutoff integrand of a test. -/
abbrev cutoffIntegrand {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Y : Ω → ℝ → ℂ → ℝ) (g r : ℝ) (f : ℂ → ℝ) (ω : Ω) (x : ℂ) : ℝ :=
  f x * Real.exp (g * Y ω (Real.exp (-r)) x - g ^ 2 / 2 * ∫ ω', Y ω' (Real.exp (-r)) x ^ 2 ∂P)

/-- The chart mass of the constant test one. -/
abbrev chartUnitMass {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (U : Set ℂ) (dens : ℂ → ℝ) (K : Set ℂ) (Y : Ω → ℝ → ℂ → ℝ) (g r : ℝ) (ω : Ω) : ℝ≥0∞ :=
  chartMass P U dens K Y g r (fun _ => 1) ω

/-- With finite unit chart mass, every bounded Borel test supported in the chart has an
integrable cutoff integrand. -/
theorem cutoffIntegrand_integrable
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (U : Set ℂ) (dens : ℂ → ℝ) (ε₀ : ℝ)
    (Y : Ω → ℝ → ℂ → ℝ)
    (hY : IsAdmissibleLogRegularization P U dens ε₀ Y) (K : Set ℂ) (g r : ℝ) (ω : Ω)
    (hω : chartUnitMass P U dens K Y g r ω ≠ ⊤) (L : ℝ) (f : ℂ → ℝ) (hf : Measurable f)
    (hfL : ∀ x, |f x| ≤ L) (hfK : ∀ x ∉ K, f x = 0) :
    Integrable (cutoffIntegrand P Y g r f ω) (logRegularizationReference U dens) := by
  refine ⟨(admissibleCutoff_integrand_measurable P U dens ε₀ Y hY g r f hf ω).aestronglyMeasurable,
    ?_⟩
  unfold HasFiniteIntegral
  conv_lhs => rhs; ext x; rw [← ofReal_norm, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  rw [lintegral_cutoff_integrand_eq_chartMass P U dens Y K g r _ (fun x => abs_nonneg _)
    (fun x hx => by rw [hfK x hx, abs_zero]) ω]
  have hle : chartMass P U dens K Y g r (fun x => |f x|) ω ≤
      ENNReal.ofReal L * chartUnitMass P U dens K Y g r ω := by
    unfold chartUnitMass chartMass wickEventMass
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_mono
    intro x
    beta_reduce
    rw [ENNReal.ofReal_one, one_mul, ← mul_assoc]
    exact mul_le_mul_left (mul_le_mul_left (ENNReal.ofReal_le_ofReal (hfL x)) _) _
  exact lt_of_le_of_lt hle (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lt_top_iff_ne_top.mpr hω))

/-- Additivity of the cutoff integral in the test. -/
theorem admissibleCutoffIntegral_add
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (U : Set ℂ) (dens : ℂ → ℝ) (ε₀ : ℝ)
    (Y : Ω → ℝ → ℂ → ℝ)
    (hY : IsAdmissibleLogRegularization P U dens ε₀ Y) (K : Set ℂ) (g r : ℝ) (ω : Ω)
    (hω : chartUnitMass P U dens K Y g r ω ≠ ⊤) (L₁ L₂ : ℝ) (f₁ f₂ : ℂ → ℝ)
    (hf₁ : Measurable f₁) (hf₂ : Measurable f₂) (hf₁L : ∀ x, |f₁ x| ≤ L₁)
    (hf₂L : ∀ x, |f₂ x| ≤ L₂) (hf₁K : ∀ x ∉ K, f₁ x = 0) (hf₂K : ∀ x ∉ K, f₂ x = 0) :
    admissibleCutoffIntegral P U dens Y g r (fun x => f₁ x + f₂ x) ω =
      admissibleCutoffIntegral P U dens Y g r f₁ ω +
        admissibleCutoffIntegral P U dens Y g r f₂ ω := by
  unfold admissibleCutoffIntegral
  rw [← integral_add (cutoffIntegrand_integrable P U dens ε₀ Y hY K g r ω hω L₁ f₁ hf₁ hf₁L hf₁K)
    (cutoffIntegrand_integrable P U dens ε₀ Y hY K g r ω hω L₂ f₂ hf₂ hf₂L hf₂K)]
  congr 1
  funext x
  ring

/-- Homogeneity of the cutoff integral in the test. -/
theorem admissibleCutoffIntegral_smul
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (U : Set ℂ) (dens : ℂ → ℝ)
    (Y : Ω → ℝ → ℂ → ℝ) (g r : ℝ) (c : ℝ) (f : ℂ → ℝ) (ω : Ω) :
    admissibleCutoffIntegral P U dens Y g r (fun x => c * f x) ω =
      c * admissibleCutoffIntegral P U dens Y g r f ω := by
  unfold admissibleCutoffIntegral
  rw [← integral_const_mul]
  ring

/-- Monotonicity of the cutoff integral in the test. -/
theorem admissibleCutoffIntegral_mono
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (U : Set ℂ) (dens : ℂ → ℝ) (ε₀ : ℝ)
    (Y : Ω → ℝ → ℂ → ℝ)
    (hY : IsAdmissibleLogRegularization P U dens ε₀ Y) (K : Set ℂ) (g r : ℝ) (ω : Ω)
    (hω : chartUnitMass P U dens K Y g r ω ≠ ⊤) (L₁ L₂ : ℝ) (f₁ f₂ : ℂ → ℝ)
    (hf₁ : Measurable f₁) (hf₂ : Measurable f₂) (hf₁L : ∀ x, |f₁ x| ≤ L₁)
    (hf₂L : ∀ x, |f₂ x| ≤ L₂) (hf₁K : ∀ x ∉ K, f₁ x = 0) (hf₂K : ∀ x ∉ K, f₂ x = 0)
    (hle : ∀ x, f₁ x ≤ f₂ x) :
    admissibleCutoffIntegral P U dens Y g r f₁ ω ≤
      admissibleCutoffIntegral P U dens Y g r f₂ ω := by
  apply integral_mono (cutoffIntegrand_integrable P U dens ε₀ Y hY K g r ω hω L₁ f₁ hf₁ hf₁L hf₁K)
    (cutoffIntegrand_integrable P U dens ε₀ Y hY K g r ω hω L₂ f₂ hf₂ hf₂L hf₂K)
  intro x
  bound

/-- Unit chart masses are finite almost surely at every admissible cutoff. -/
theorem chartUnitMass_ne_top_ae
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (U : Set ℂ) (dens : ℂ → ℝ) (ε₀ : ℝ)
    (Y : Ω → ℝ → ℂ → ℝ)
    (hY : IsAdmissibleLogRegularization P U dens ε₀ Y)
    (K : Set ℂ) (hK : IsCompact K) (hKU : K ⊆ U) (g r : ℝ) (hr : Real.exp (-r) ≤ ε₀) :
    ∀ᵐ ω ∂P, chartUnitMass P U dens K Y g r ω ≠ ⊤ := by
  filter_upwards [ae_lt_top (wickEventMass_measurable P U dens ε₀ Y hY _ g r Set.univ MeasurableSet.univ _ measurable_const) (ne_top_of_le_ne_top
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (admissible_logRegularization_reference_measure_ne_top P U dens ε₀ Y hY K hK hKU)) (lintegral_chartMass_le P U dens ε₀ Y hY K g r hr 1 (fun _ => 1) measurable_const
      (fun _ => le_rfl)))] with ω hω
  exact hω.ne

end DOZZ.Assembly

end

section

/-! The circle cutoff chaos as an admissible cutoff integral, the intensity upper bound of every circle GMC version, and continuous `L¹` approximation of bounded Borel tests. -/

/-! ### The circle cutoff chaos

The circle-average cutoff chaos as an admissible cutoff integral.

For every Borel test, the integral against `DOZZ.regularizedGMC` is the admissible cutoff integral
of the circle regularization on the whole plane. Hence the cutoff `L¹` Cauchy estimate holds for the
circle chaos, uniformly over compact charge sets and bounded Borel tests supported in a compact
set. -/

open MeasureTheory _root_.ProbabilityTheory Filter Topology _root_.Set
open scoped _root_.ENNReal _root_.NNReal Distributions

namespace DOZZ.Assembly

open DOZZ.Proofs

/-- The circle average as an admissible regularization in the cutoff radius `ε = e^{-r}`. -/
abbrev circleRegularization {Ω : Type*} (Xc : Ω → ℂ → ℝ → ℝ) :
    Ω → ℝ → ℂ → ℝ :=
  fun ω ε x => Xc ω x (Real.log (1 / ε))

/-- The reference density of the circle chaos. -/
abbrev circleDensity : ℂ → ℝ := fun x => normPlus x ^ (-4 : ℝ)

theorem circleRegularization_admissible
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (Xc : Ω → ℂ → ℝ → ℝ) (hXc : IsCircleAverage P X Xc) :
    IsAdmissibleLogRegularization P Set.univ circleDensity 1 (circleRegularization Xc) :=
  DOZZ.Proofs.isCircleAverage_admissible P X hX Xc hXc Set.univ isOpen_univ

theorem logRegularizationReference_univ_circleDensity :
    logRegularizationReference Set.univ circleDensity = gmcReferenceMeasure := by
  unfold logRegularizationReference gmcReferenceMeasure
  simp

/-- Integrals of Borel tests against the circle cutoff chaos are admissible cutoff integrals. -/
theorem integral_regularizedGMC_eq_admissibleCutoffIntegral
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (Xc : Ω → ℂ → ℝ → ℝ) (hXc : IsCircleAverage P X Xc)
    (γ r : ℝ) (f : ℂ → ℝ) (ω : Ω) :
    ∫ x, f x ∂regularizedGMC P Xc γ r ω =
      admissibleCutoffIntegral P Set.univ circleDensity (circleRegularization Xc) γ r f ω := by
  classical
  let V : ℂ → ℝ := fun x => ∫ ω', Xc ω' x r ^ 2 ∂P
  have hVmeas : Measurable V := by
    let _ := hX.1
    exact (((hXc.1 r).comp measurable_swap).pow_const 2).stronglyMeasurable.integral_prod_right.measurable
  have hweightMeas : Measurable (normPlus · ^ (-4 : ℝ)) := by
    unfold normPlus
    fun_prop
  let d₀ : ℂ → ℝ := (normPlus · ^ (-4 : ℝ))
  let d₁ : ℂ → ℝ := fun x =>
    Real.exp (γ * Xc ω x r - γ ^ 2 / 2 * V x) * normPlus x ^ (-4 : ℝ)
  have hd₁ : Measurable d₁ := by
    have hfield : Measurable (Xc ω · r) :=
      (hXc.1 r).comp (measurable_const.prodMk measurable_id)
    fun_prop
  have he₀ : Measurable (fun x => ENNReal.ofReal (d₀ x)) :=
    ENNReal.measurable_ofReal.comp hweightMeas
  have he₁ : Measurable (fun x => ENNReal.ofReal (d₁ x)) := ENNReal.measurable_ofReal.comp hd₁
  have hd₀nonneg (x : ℂ) : 0 ≤ d₀ x :=
    Real.rpow_nonneg (le_of_lt (by simp [normPlus])) _
  have hd₁nonneg (x : ℂ) : 0 ≤ d₁ x :=
    mul_nonneg (Real.exp_nonneg _) (Real.rpow_nonneg (le_of_lt (by simp [normPlus])) _)
  conv_lhs => equals ∫ x, (ENNReal.ofReal (d₁ x)).toReal * f x ∂volume =>
    rw [regularizedGMC, integral_withDensity_eq_integral_toReal_smul he₁
      (ae_of_all _ fun x => ENNReal.ofReal_lt_top)]
    apply integral_congr_ae
    filter_upwards [] with x
    simp only [smul_eq_mul, d₁, V]
  conv_rhs => equals ∫ x, (ENNReal.ofReal (d₀ x)).toReal * (f x * Real.exp
    (γ * Xc ω x r - γ ^ 2 / 2 * V x)) ∂volume =>
    unfold admissibleCutoffIntegral
    rw [logRegularizationReference, Measure.restrict_univ,
      integral_withDensity_eq_integral_toReal_smul he₀ (ae_of_all _ fun x => ENNReal.ofReal_lt_top)]
    apply integral_congr_ae
    filter_upwards [] with x
    simp only [circleRegularization, one_div, Real.log_inv, Real.log_exp, neg_neg, smul_eq_mul, V,
      d₀]
  apply integral_congr_ae
  filter_upwards [] with x
  rw [ENNReal.toReal_ofReal (hd₀nonneg x), ENNReal.toReal_ofReal (hd₁nonneg x)]
  ring

/-- The admissible cutoff integral of a Borel test is measurable in the sample. -/
theorem admissibleCutoffIntegral_measurable
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (U : Set ℂ) (dens : ℂ → ℝ) (ε₀ : ℝ)
    (Y : Ω → ℝ → ℂ → ℝ)
    (hY : IsAdmissibleLogRegularization P U dens ε₀ Y) (g r : ℝ) (f : ℂ → ℝ)
    (hf : Measurable f) :
    Measurable (admissibleCutoffIntegral P U dens Y g r f) := by
  have hv := admissibleLogRegularization_variance_measurable P U dens ε₀ Y hY (Real.exp (-r))
  have hv' : Measurable (fun x => ∫ ω', Y ω' (Real.exp (-r)) x ^ 2 ∂P) := by
    have heq : (fun x => ∫ ω', Y ω' (Real.exp (-r)) x ^ 2 ∂P) =
        fun x => gaussianVariance P (fun ω => Y ω (Real.exp (-r)) x) := by
      funext x
      unfold gaussianVariance gaussianCovariance
      simp only [pow_two]
    exact heq ▸ hv
  have hfield : Measurable (fun q : Ω × ℂ => Y q.1 (Real.exp (-r)) q.2) :=
    hY.measurableAtScale _
  have hF : Measurable (fun q : Ω × ℂ => f q.2 * Real.exp (g * Y q.1 (Real.exp (-r)) q.2 -
      g ^ 2 / 2 * ∫ ω', Y ω' (Real.exp (-r)) q.2 ^ 2 ∂P)) := by
    have h2 : Measurable (fun q : Ω × ℂ => ∫ ω', Y ω' (Real.exp (-r)) q.2 ^ 2 ∂P) :=
      hv'.comp measurable_snd
    have h3 : Measurable (fun q : Ω × ℂ => f q.2) := hf.comp measurable_snd
    fun_prop
  exact hF.stronglyMeasurable.integral_prod_right.measurable

/-- Test integrals against the circle cutoff chaos are measurable in the sample. -/
theorem regularizedGMC_integral_measurable
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (Xc : Ω → ℂ → ℝ → ℝ) (hXc : IsCircleAverage P X Xc)
    (γ r : ℝ) (f : ℂ → ℝ) (hf : Measurable f) :
    Measurable (fun ω => ∫ x, f x ∂regularizedGMC P Xc γ r ω) := by
  have : IsProbabilityMeasure P := hX.1
  have heq : (fun ω => ∫ x, f x ∂regularizedGMC P Xc γ r ω) =
      admissibleCutoffIntegral P Set.univ circleDensity (circleRegularization Xc) γ r f := by
    funext ω
    exact integral_regularizedGMC_eq_admissibleCutoffIntegral P X hX Xc hXc γ r f ω
  exact heq ▸ admissibleCutoffIntegral_measurable P Set.univ circleDensity 1 _
    (circleRegularization_admissible P X hX Xc hXc) γ r f hf

/-- The circle cutoff chaos is uniformly `L¹` Cauchy over compact subcritical charge sets and
bounded Borel tests supported in a compact set. -/
theorem regularizedGMC_integral_L1_uniform_cauchy
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (Xc : Ω → ℂ → ℝ → ℝ) (hXc : IsCircleAverage P X Xc)
    (I : Set ℝ) (hI : IsCompact I) (hI2 : I ⊆ Ioo 0 2)
    (K : Set ℂ) (hK : IsCompact K) (L : ℝ) (ε : ℝ) (hε : 0 < ε) :
    ∃ R : ℝ, ∀ r s : ℝ, R ≤ r → R ≤ s → ∀ γ ∈ I, ∀ f : ℂ → ℝ, Measurable f →
      (∀ x, |f x| ≤ L) → (∀ x ∉ K, f x = 0) →
      ∫⁻ ω, ENNReal.ofReal |∫ x, f x ∂regularizedGMC P Xc γ r ω -
        ∫ x, f x ∂regularizedGMC P Xc γ s ω| ∂P < ENNReal.ofReal ε := by
  have : IsProbabilityMeasure P := hX.1
  obtain ⟨R, hR⟩ := admissibleCutoffIntegral_L1_uniform_cauchy P Set.univ circleDensity 1 _
    (circleRegularization_admissible P X hX Xc hXc) K hK (Set.subset_univ K) I hI hI2 L ε hε
  refine ⟨R, fun r s hr hs γ hγ f hf hfL hfK => ?_⟩
  simp only [integral_regularizedGMC_eq_admissibleCutoffIntegral P X hX Xc hXc]
  exact hR r s hr hs γ hγ f hf hfL hfK

end DOZZ.Assembly

/-! ### Intensity upper bound

The intensity of any circle GMC version is at most the reference measure.

Fatou along convergence in measure gives the bound for nonnegative bounded continuous tests;
continuous ramps up to an open set give it for open sets; outer regularity of the finite reference
measure gives it for Borel sets; and the bind of the measurable version integrates every
nonnegative Borel test. -/

open MeasureTheory _root_.ProbabilityTheory Filter Topology _root_.Set
open scoped _root_.ENNReal _root_.NNReal Distributions BoundedContinuousFunction

namespace DOZZ.Assembly

open DOZZ.Proofs

/-- A circle GMC version converges along the cutoffs of every circle-average witness. -/
theorem isGMCOf_tendstoInMeasure
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (Xc : Ω → ℂ → ℝ → ℝ) (hXc : IsCircleAverage P X Xc)
    (γ : ℝ) (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M) (f : ℂ →ᵇ ℝ) :
    TendstoInMeasure P (fun r ω => ∫ x, f x ∂regularizedGMC P Xc γ r ω) atTop
      (fun ω => ∫ x, f x ∂M ω) := by
  obtain ⟨Xc', hXc', hconv⟩ := hM.2
  refine (hconv f).congr_left (fun r => ?_)
  filter_upwards [regularizedGMC_ae_eq_of_circleAverage P X hX Xc' Xc hXc' hXc γ r] with ω hω
  rw [hω]

/-- Fatou bound for a nonnegative bounded continuous test against a circle GMC version. -/
theorem isGMCOf_lintegral_ofReal_integral_le
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (γ : ℝ) (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M) (f : ℂ →ᵇ ℝ) (hf : ∀ x, 0 ≤ f x) :
    ∫⁻ ω, ENNReal.ofReal (∫ x, f x ∂M ω) ∂P ≤
      ∫⁻ x, ENNReal.ofReal (f x) ∂gmcReferenceMeasure := by
  obtain ⟨Xc, hXc, -⟩ := hM.2
  apply lintegral_ofReal_limit_le_of_tendstoInMeasure P _ _ _
    (regularizedGMC_integral_measurable P X hX Xc hXc γ · f f.continuous.measurable)
    (isGMCOf_tendstoInMeasure P X hX Xc hXc γ M hM f)
  intro r
  refine le_of_le_of_eq ?_ (regularizedGMC_lintegral_test_eq_reference P X hX Xc hXc γ r _
    (ENNReal.measurable_ofReal.comp f.continuous.measurable))
  apply lintegral_mono
  intro ω
  beta_reduce
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hf)
    f.continuous.measurable.aestronglyMeasurable]
  exact ENNReal.ofReal_toReal_le

/-- Continuous ramps increasing to the indicator of an open set with nonempty complement. -/
def openRamp (V : Set ℂ) (n : ℕ) : ℂ →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x => min 1 ((n : ℝ) * Metric.infDist x Vᶜ))
    (continuous_const.min (continuous_const.mul (Metric.continuous_infDist_pt _))) 1
    (fun x => by
      have h0 : 0 ≤ min 1 ((n : ℝ) * Metric.infDist x Vᶜ) :=
        le_min zero_le_one (mul_nonneg (Nat.cast_nonneg _) Metric.infDist_nonneg)
      rw [Real.norm_eq_abs, abs_of_nonneg h0]
      exact min_le_left _ _)

theorem openRamp_apply (V : Set ℂ) (n : ℕ) (x : ℂ) :
    openRamp V n x = min 1 (n * Metric.infDist x Vᶜ) := rfl

theorem openRamp_nonneg (V : Set ℂ) (n : ℕ) (x : ℂ) : 0 ≤ openRamp V n x := by
  exact le_min zero_le_one (mul_nonneg (Nat.cast_nonneg _) Metric.infDist_nonneg)

theorem openRamp_le_indicator (V : Set ℂ) (n : ℕ) (x : ℂ) : ENNReal.ofReal (openRamp V n x) ≤ V.indicator (fun _ => 1) x := by
  by_cases hx : x ∈ V
  · rw [Set.indicator_of_mem hx, openRamp_apply]
    bound
  · simp [Set.indicator_of_notMem hx, openRamp_apply,
      Metric.infDist_zero_of_mem (show x ∈ Vᶜ from hx)]

theorem openRamp_mono (V : Set ℂ) (x : ℂ) : Monotone (openRamp V · x) := by
  intro n m hnm
  apply min_le_min le_rfl
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hnm) Metric.infDist_nonneg

theorem openRamp_tendsto (V : Set ℂ) (hV : IsOpen V) (hVc : Vᶜ.Nonempty) (x : ℂ) :
    Tendsto (fun n => ENNReal.ofReal (openRamp V n x)) atTop
      (𝓝 (V.indicator (fun _ => 1) x)) := by
  by_cases hx : x ∈ V
  · rw [Set.indicator_of_mem hx]
    have hpos :=
      (hV.isClosed_compl.notMem_iff_infDist_pos hVc).mp (· hx)
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / Metric.infDist x Vᶜ)
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop N] with n hn
    rw [openRamp_apply, min_eq_left (by
          have h1 : 1 / Metric.infDist x Vᶜ < n := lt_of_lt_of_le hN (by exact_mod_cast hn)
          rw [div_lt_iff₀ hpos] at h1
          linarith),
      ENNReal.ofReal_one]
  · rw [Set.indicator_of_notMem hx]
    apply tendsto_const_nhds.congr'
    filter_upwards [] with n
    simp [openRamp_apply, Metric.infDist_zero_of_mem (show x ∈ Vᶜ from hx)]

/-- A measurable random measure is bounded in expectation by the reference measure on every open
set, given the bound for all nonnegative bounded continuous tests. -/
theorem lintegral_measure_isOpen_le_of_test_bound
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (N : Ω → Measure ℂ) (hN : Measurable N)
    (ν : Measure ℂ)
    (htest : ∀ f : ℂ →ᵇ ℝ, (∀ x, 0 ≤ f x) →
      ∫⁻ ω, ∫⁻ x, ENNReal.ofReal (f x) ∂N ω ∂P ≤ ∫⁻ x, ENNReal.ofReal (f x) ∂ν)
    (V : Set ℂ) (hV : IsOpen V) :
    ∫⁻ ω, N ω V ∂P ≤ ν V := by
  by_cases hVc : Vᶜ.Nonempty
  · have hrampMeas (n : ℕ) : Measurable (fun x => ENNReal.ofReal (openRamp V n x)) :=
      ENNReal.measurable_ofReal.comp (openRamp V n).continuous.measurable
    have hmono (ω : Ω) : Monotone (fun n => ∫⁻ x, ENNReal.ofReal (openRamp V n x) ∂N ω) :=
      fun n m hnm => lintegral_mono fun x => ENNReal.ofReal_le_ofReal (openRamp_mono V x hnm)
    have hpoint (ω : Ω) : N ω V = ⨆ n, ∫⁻ x, ENNReal.ofReal (openRamp V n x) ∂N ω := by
      rw [← lintegral_iSup hrampMeas (fun n m hnm x =>
        ENNReal.ofReal_le_ofReal (openRamp_mono V x hnm))]
      have hlim (x : ℂ) :=
        tendsto_nhds_unique (tendsto_atTop_iSup fun n m hnm =>
          ENNReal.ofReal_le_ofReal (openRamp_mono V x hnm)) (openRamp_tendsto V hV hVc x)
      simp [hlim, lintegral_indicator_const hV.measurableSet, one_mul]
    have hmeasω (n : ℕ) :=
      (Measure.measurable_lintegral (hrampMeas n)).comp hN
    simp [hpoint]
    refine le_of_eq_of_le (lintegral_iSup hmeasω (fun n m hnm ω => hmono ω hnm)) ?_
    apply iSup_le
    intro n
    refine (htest _ (openRamp_nonneg V n)).trans ?_
    calc ∫⁻ x, ENNReal.ofReal (openRamp V n x) ∂ν ≤
          ∫⁻ x, V.indicator (fun _ => 1) x ∂ν :=
          lintegral_mono (openRamp_le_indicator V n)
      _ = ν V := by rw [lintegral_indicator_const hV.measurableSet, one_mul]
  · have hVuniv : V = Set.univ := by
      rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at hVc
      exact hVc
    subst hVuniv
    simpa using htest (BoundedContinuousFunction.const ℂ 1) (fun _ => zero_le_one)

/-- A measurable random measure bounded in expectation by a finite reference measure on open
sets is bounded by it on every Borel set. -/
theorem lintegral_measure_le_of_isOpen_bound
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (N : Ω → Measure ℂ)
    (ν : Measure ℂ) [IsFiniteMeasure ν]
    (hopen : ∀ V : Set ℂ, IsOpen V → ∫⁻ ω, N ω V ∂P ≤ ν V) (A : Set ℂ) :
    ∫⁻ ω, N ω A ∂P ≤ ν A := by
  apply le_of_forall_gt
  intro c hc
  obtain ⟨V, hAV, hV, hVc⟩ := A.exists_isOpen_lt_of_lt c hc
  exact lt_of_le_of_lt ((lintegral_mono fun ω => measure_mono hAV).trans (hopen V hV)) hVc

/-- Intensity upper bound for a circle GMC version: for every nonnegative Borel test, the
expected integral against the random measure is at most its reference integral. -/
theorem isGMCOf_lintegral_le
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2) (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (φ : ℂ → ℝ≥0∞) (hφ : Measurable φ) :
    ∫⁻ ω, ∫⁻ x, φ x ∂M ω ∂P ≤ ∫⁻ x, φ x ∂gmcReferenceMeasure := by
  have : IsFiniteMeasure gmcReferenceMeasure :=
    ⟨lt_top_iff_ne_top.mpr gmcReferenceMeasure_univ_ne_top⟩
  obtain ⟨N, hNmeas, hNfin, hMN⟩ :=
    DOZZ.Proofs.equatorGFF_GMC_measurable_version P X hX γ hγ hγ2 M hM
  refine le_of_eq_of_le ?_ (lintegral_mono' (by
    rw [Measure.le_iff]
    intro s hs
    rw [Measure.bind_apply hs hNmeas.aemeasurable]
    exact lintegral_measure_le_of_isOpen_bound P N gmcReferenceMeasure (lintegral_measure_isOpen_le_of_test_bound P N hNmeas gmcReferenceMeasure (by
      intro f hf
      refine le_trans (le_of_eq ?_) (isGMCOf_lintegral_ofReal_integral_le P X hX γ M hM f hf)
      apply lintegral_congr_ae
      filter_upwards [hMN] with ω hω
      rw [hω, ← ofReal_integral_eq_lintegral_ofReal
        (f.integrable (N ω)) (ae_of_all _ hf)])) s) le_rfl)
  refine Eq.trans ?_ (Measure.lintegral_bind hNmeas.aemeasurable
    hφ.aemeasurable).symm
  apply lintegral_congr_ae
  filter_upwards [hMN] with ω hω
  rw [hω]

end DOZZ.Assembly

/-! ### Continuous approximation of Borel tests

Bounded Borel tests supported in a ball are `L¹`-approximated, for any finite measure on the
plane, by continuous tests with the same bound supported in a slightly larger ball.

A compactly supported continuous approximation is clamped to the bound and cut off outside the
larger ball; both operations only decrease the pointwise distance to the test. -/

open MeasureTheory Filter Topology _root_.Set
open scoped _root_.ENNReal _root_.NNReal

namespace DOZZ.Assembly

/-- Clamping to `[-L, L]`. -/
def clampAbs (L t : ℝ) : ℝ := max (-L) (min L t)

theorem continuous_clampAbs (L : ℝ) : Continuous (clampAbs L) :=
  continuous_const.max (continuous_const.min continuous_id)

theorem abs_clampAbs_le (L t : ℝ) (hL : 0 ≤ L) : |clampAbs L t| ≤ L := by
  unfold clampAbs
  grind

theorem abs_clampAbs_le_abs (L t : ℝ) (hL : 0 ≤ L) : |clampAbs L t| ≤ |t| := by
  unfold clampAbs
  grind

theorem abs_sub_clampAbs_le (L s t : ℝ) (hs : |s| ≤ L) : |s - clampAbs L t| ≤ |s - t| := by
  unfold clampAbs
  grind

/-- The radial cutoff equal to one on the ball of radius `ρ` and vanishing off radius `ρ + 1`. -/
def ballCutoff (ρ : ℝ) (x : ℂ) : ℝ := max 0 (min 1 (ρ + 1 - ‖x‖))

theorem continuous_ballCutoff (ρ : ℝ) : Continuous (ballCutoff ρ) := by
  unfold ballCutoff
  fun_prop

theorem ballCutoff_nonneg (ρ : ℝ) (x : ℂ) : 0 ≤ ballCutoff ρ x := le_max_left _ _

theorem ballCutoff_le_one (ρ : ℝ) (x : ℂ) : ballCutoff ρ x ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)

theorem ballCutoff_eq_one (ρ : ℝ) (x : ℂ) (hx : ‖x‖ ≤ ρ) : ballCutoff ρ x = 1 := by
  unfold ballCutoff
  grind

theorem ballCutoff_eq_zero (ρ : ℝ) (x : ℂ) (hx : ρ + 1 < ‖x‖) : ballCutoff ρ x = 0 := by
  unfold ballCutoff
  grind

/-- Continuous `L¹` approximation of bounded Borel tests with bound and support control. -/
theorem exists_continuous_L1_approx
    (ν : Measure ℂ) [IsFiniteMeasure ν] (ρ L : ℝ) (f : ℂ → ℝ) (hf : Measurable f)
    (hfL : ∀ x, |f x| ≤ L) (hfρ : ∀ x, ρ < ‖x‖ → f x = 0) (δ : ℝ≥0∞) (hδ : δ ≠ 0) :
    ∃ h : ℂ → ℝ, Continuous h ∧ (∀ x, |h x| ≤ L) ∧ (∀ x, ρ + 1 < ‖x‖ → h x = 0) ∧
      ∫⁻ x, ENNReal.ofReal |f x - h x| ∂ν ≤ δ := by
  have hL := (abs_nonneg _).trans (hfL 0)
  have hfint : Integrable f ν :=
    Integrable.of_bound hf.aestronglyMeasurable L (ae_of_all _ fun x => hfL x)
  obtain ⟨g, -, hg, hgcont, -⟩ := hfint.exists_hasCompactSupport_lintegral_sub_le hδ
  refine ⟨fun x => ballCutoff ρ x * clampAbs L (g x),
    (continuous_ballCutoff ρ).mul ((continuous_clampAbs L).comp hgcont), ?_, ?_, ?_⟩
  · intro x
    rw [abs_mul, abs_of_nonneg (ballCutoff_nonneg ρ x)]
    exact le_of_le_of_eq (mul_le_mul (ballCutoff_le_one ρ x) (abs_clampAbs_le L _ hL) (abs_nonneg _) zero_le_one) (one_mul L)
  · intro x hx
    show ballCutoff ρ x * clampAbs L (g x) = 0
    rw [ballCutoff_eq_zero ρ x hx, zero_mul]
  · refine le_trans (lintegral_mono fun x => ?_) hg
    rw [Real.enorm_eq_ofReal_abs]
    apply ENNReal.ofReal_le_ofReal
    show |f x - ballCutoff ρ x * clampAbs L (g x)| ≤ |f x - g x|
    by_cases hx : ‖x‖ ≤ ρ
    · rw [ballCutoff_eq_one ρ x hx, one_mul]
      exact abs_sub_clampAbs_le L _ _ (hfL x)
    · rw [hfρ x (lt_of_not_ge hx), zero_sub, abs_neg, zero_sub, abs_neg, abs_mul,
        abs_of_nonneg (ballCutoff_nonneg ρ x)]
      refine le_of_le_of_eq (mul_le_mul (ballCutoff_le_one ρ x) (abs_clampAbs_le_abs L _ hL) (abs_nonneg _)
        zero_le_one) ?_
      exact one_mul _

/-- The real distance of two integrals is at most the integral of the distance, for any two
measurable functions, integrable or not. -/
theorem ofReal_abs_integral_sub_le_lintegral {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (f h : α → ℝ) (hf : Measurable f) (hh : Measurable h) :
    ENNReal.ofReal |∫ x, f x ∂μ - ∫ x, h x ∂μ| ≤ ∫⁻ x, ENNReal.ofReal |f x - h x| ∂μ := by
  by_cases hfi : Integrable f μ
  · by_cases hhi : Integrable h μ
    · rw [← integral_sub hfi hhi, ← Real.enorm_eq_ofReal_abs]
      refine (enorm_integral_le_lintegral_enorm _).trans (le_of_eq ?_)
      simp_rw [Real.enorm_eq_ofReal_abs]
    · have hnot : ¬ Integrable (fun x => f x - h x) μ := by
        intro hsub
        apply hhi
        exact (hfi.sub hsub).congr (ae_of_all _ fun x => sub_sub_cancel _ _)
      have htop : ∫⁻ x, ‖f x - h x‖ₑ ∂μ = ⊤ := by
        by_contra hne
        exact hnot ⟨(hf.sub hh).aestronglyMeasurable, lt_top_iff_ne_top.mpr hne⟩
      simp_rw [Real.enorm_eq_ofReal_abs] at htop
      exact htop ▸ le_top
  · by_cases hhi : Integrable h μ
    · have hnot : ¬ Integrable (fun x => f x - h x) μ := by
        intro hsub
        apply hfi
        exact (hsub.add hhi).congr (ae_of_all _ fun x => sub_add_cancel _ _)
      have htop : ∫⁻ x, ‖f x - h x‖ₑ ∂μ = ⊤ := by
        by_contra hne
        exact hnot ⟨(hf.sub hh).aestronglyMeasurable, lt_top_iff_ne_top.mpr hne⟩
      simp_rw [Real.enorm_eq_ofReal_abs] at htop
      exact htop ▸ le_top
    · rw [integral_undef hfi, integral_undef hhi, sub_self, abs_zero, ENNReal.ofReal_zero]
      exact zero_le

end DOZZ.Assembly

end

section

/-! Uniform `L¹` convergence of the circle cutoff chaos (proof of `DOZZ.equatorGFF_GMC_uniform_L1`)
and `L¹` continuity of circle GMC masses in the charge (proof of
`DOZZ.equatorGFF_GMC_L1_continuous_gamma`). -/

/-! ### Uniform `L¹` convergence

Uniform `L¹` convergence of the circle cutoff chaos to the GMC, uniformly over compact
charge intervals and bounded Borel tests supported in a compact set.

Continuous tests converge uniformly by the cutoff `L¹` Cauchy estimate and Fatou along convergence
in measure. A Borel test is within any prescribed reference `L¹` distance of a continuous test
with the same bound; both the cutoff chaos and the limit have intensity at most the reference
measure, so this distance controls both approximation errors. -/

open MeasureTheory _root_.ProbabilityTheory Filter Topology TopologicalSpace _root_.Set
open scoped Distributions _root_.ENNReal _root_.NNReal

namespace DOZZ.Proofs

open DOZZ.Assembly

/-- Uniform `L¹` convergence of regularized GMC masses on compact charge intervals, uniformly
over bounded Borel tests supported in a compact set. -/
theorem equatorGFF_GMC_uniform_L1
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X) (Xc : Ω → ℂ → ℝ → ℝ)
    (hXc : IsCircleAverage P X Xc) (Mfam : ℝ → Ω → Measure ℂ)
    (hMfam : ∀ γ ∈ Set.Ioo (0 : ℝ) 2, IsGMCOf P X γ (Mfam γ))
    (I : Set ℝ) (hI : IsCompact I) (hI2 : I ⊆ Set.Ioo 0 2)
    (K : Set ℂ) (hK : IsCompact K) (Lb : ℝ) :
    Tendsto (fun r : ℝ => ⨆ γ ∈ I, ⨆ (f : ℂ → ℝ) (_ : Measurable f)
        (_ : ∀ x, |f x| ≤ Lb) (_ : ∀ x ∉ K, f x = 0),
        ∫⁻ ω, ENNReal.ofReal
          |∫ x, f x ∂regularizedGMC P Xc γ r ω - ∫ x, f x ∂Mfam γ ω| ∂P)
      atTop (𝓝 0) := by
  classical
  have : IsProbabilityMeasure P := hX.1
  have : IsFiniteMeasure gmcReferenceMeasure :=
    ⟨lt_top_iff_ne_top.mpr gmcReferenceMeasure_univ_ne_top⟩
  obtain ⟨ρ, hρ⟩ : ∃ ρ, K ⊆ Metric.closedBall 0 ρ := hK.isBounded.subset_closedBall 0
  set Lb' : ℝ := max Lb 0 with hLb'def
  set K' : Set ℂ := Metric.closedBall 0 (ρ + 1) with hK'def
  have hK' : IsCompact K' := isCompact_closedBall _ _
  let ι := {p : ℝ × (ℂ → ℝ) // p.1 ∈ I ∧ Continuous p.2 ∧ (∀ x, |p.2 x| ≤ Lb') ∧
    ∀ x, ρ + 1 < ‖x‖ → p.2 x = 0}
  let bcf : ι → BoundedContinuousFunction ℂ ℝ := fun i => BoundedContinuousFunction.ofNormedAddCommGroup _
    i.2.2.1 Lb' (fun x => by exact i.2.2.2.1 x)
  let F : ℝ → ι → Ω → ℝ := fun r i ω => ∫ x, i.1.2 x ∂regularizedGMC P Xc i.1.1 r ω
  let G : ι → Ω → ℝ := fun i ω => ∫ x, i.1.2 x ∂Mfam i.1.1 ω
  have hFmeas : ∀ r i, Measurable (F r i) := fun r i =>
    regularizedGMC_integral_measurable P X hX Xc hXc _ r _ i.2.2.1.measurable
  have hFG : ∀ i, TendstoInMeasure P (F · i) atTop (G i) := fun i =>
    isGMCOf_tendstoInMeasure P X hX Xc hXc i.1.1 (Mfam i.1.1) (hMfam _ (hI2 i.2.1)) (bcf i)
  have hCauchy : ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, ∀ r ≥ R, ∀ s ≥ R, ∀ i,
      ∫⁻ ω, ENNReal.ofReal |F r i ω - F s i ω| ∂P < ENNReal.ofReal ε := by
    intro ε hε
    obtain ⟨R, hR⟩ := regularizedGMC_integral_L1_uniform_cauchy P X hX Xc hXc I hI hI2 K' hK'
      Lb' ε hε
    refine ⟨R, fun r hr s hs i => hR r s hr hs i.1.1 i.2.1 i.1.2 i.2.2.1.measurable i.2.2.2.1
      (fun x hx => i.2.2.2.2 x ?_)⟩
    simpa [K', Metric.mem_closedBall, dist_zero_right] using hx
  /- A family of cutoff observables that is uniformly Cauchy in L¹ and converges in measure
coordinatewise converges uniformly in L¹ to those specified limits. -/
  have hS :
      Tendsto (fun r => ⨆ i,
        ∫⁻ ω, ENNReal.ofReal |F r i ω - G i ω| ∂P) atTop (𝓝 0) := by
    refine ENNReal.tendsto_nhds_zero.2 ?_
    intro δ hδ
    let η : ℝ≥0∞ := min δ 1
    have hηpos := lt_min hδ one_pos
    have hηtop : η ≠ ∞ := ne_of_lt (lt_of_le_of_lt (min_le_right _ _) ENNReal.one_lt_top)
    have hηeq := ENNReal.ofReal_toReal hηtop
    have hηrealpos := ENNReal.toReal_pos hηpos.ne' hηtop
    obtain ⟨R, hR⟩ := hCauchy (η.toReal / 2) (by positivity)
    have hEventually : ∀ᶠ r : ℝ in atTop,
        (⨆ i, ∫⁻ ω, ENNReal.ofReal |F r i ω - G i ω| ∂P) < δ := by
      filter_upwards [eventually_ge_atTop R] with r hr
      have hbound (i : ι) :
          ∫⁻ ω, ENNReal.ofReal |F r i ω - G i ω| ∂P ≤
            ENNReal.ofReal (η.toReal / 2) := by
        apply lintegral_abs_sub_limit_le_of_uniform_l1_cauchy
          P _ _ (hFmeas · i) (hFG i) r R
          _
        intro s hs
        exact (hR r hr s hs i).le
      exact lt_of_le_of_lt (iSup_le hbound) (lt_of_lt_of_le (lt_of_lt_of_eq ((ENNReal.ofReal_lt_ofReal_iff hηrealpos).2 (by linarith)) hηeq) (min_le_left _ _))
    filter_upwards [hEventually] with r hr
    exact hr.le
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hS (fun r => zero_le)
    (fun r => ?_)
  refine iSup₂_le fun γ hγ => iSup_le fun f => iSup_le fun hf => iSup_le fun hfL =>
    iSup_le fun hfK => ?_
  have hγ2 := hI2 hγ
  have hM := hMfam γ hγ2
  obtain ⟨N, hNmeas, -, hMN⟩ :=
    DOZZ.Proofs.equatorGFF_GMC_measurable_version P X hX γ hγ2.1 hγ2.2 _ hM
  apply ENNReal.le_of_forall_pos_le_add
  intro δ hδ _
  have hδ2 : ((δ / 2 : ℝ≥0) : ℝ≥0∞) ≠ 0 := by
    positivity
  have hfρ : ∀ x, ρ < ‖x‖ → f x = 0 := fun x hx => hfK x (fun hxK => by
    have := hρ hxK
    rw [Metric.mem_closedBall, dist_zero_right] at this
    linarith)
  obtain ⟨h, hcont, hhL, hhsupp, happrox⟩ := exists_continuous_L1_approx gmcReferenceMeasure ρ
    Lb' f hf (fun x => (hfL x).trans (le_max_left _ _)) hfρ _ hδ2
  let i : ι := ⟨(γ, h), hγ, hcont, hhL, hhsupp⟩
  have hfh : Measurable (fun x => ENNReal.ofReal |f x - h x|) :=
    ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp (hf.sub hcont.measurable))
  have hhf : Measurable (fun x => ENNReal.ofReal |h x - f x|) :=
    ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp (hcont.measurable.sub hf))
  have hpt : ∀ᵐ ω ∂P, ENNReal.ofReal |∫ x, f x ∂regularizedGMC P Xc γ r ω -
      ∫ x, f x ∂Mfam γ ω| ≤
      ∫⁻ x, ENNReal.ofReal |f x - h x| ∂regularizedGMC P Xc γ r ω +
        (ENNReal.ofReal |F r i ω - G i ω| + ∫⁻ x, ENNReal.ofReal |h x - f x| ∂N ω) := by
    filter_upwards [hMN] with ω hω
    set A := ∫ x, f x ∂regularizedGMC P Xc γ r ω
    set A' := ∫ x, h x ∂regularizedGMC P Xc γ r ω
    set B' := ∫ x, h x ∂Mfam γ ω
    set B := ∫ x, f x ∂Mfam γ ω
    have hFi : F r i ω = A' := rfl
    have hGi : G i ω = B' := rfl
    rw [hFi, hGi]
    calc ENNReal.ofReal |A - B| ≤ ENNReal.ofReal (|A - A'| + |A' - B'| + |B' - B|) := by
          apply ENNReal.ofReal_le_ofReal
          grind
      _ = ENNReal.ofReal |A - A'| + (ENNReal.ofReal |A' - B'| + ENNReal.ofReal |B' - B|) := by
          rw [ENNReal.ofReal_add (by positivity) (abs_nonneg _),
            ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _), add_assoc]
      _ ≤ _ := by
          gcongr
          · exact ofReal_abs_integral_sub_le_lintegral _ f h hf hcont.measurable
          · exact hω.symm ▸ ofReal_abs_integral_sub_le_lintegral _ h f hcont.measurable hf
  have ha : Measurable (fun ω => ∫⁻ x, ENNReal.ofReal |f x - h x| ∂regularizedGMC P Xc γ r ω) :=
    (Measure.measurable_lintegral hfh).comp (regularizedGMC_measurable P X hX Xc hXc γ r)
  have hc : Measurable (fun ω => ∫⁻ x, ENNReal.ofReal |h x - f x| ∂N ω) :=
    (Measure.measurable_lintegral hhf).comp hNmeas
  refine le_of_le_of_eq (b := ((δ / 2 : ℝ≥0) : ℝ≥0∞) + ((⨆ j, ∫⁻ ω, ENNReal.ofReal |F r j ω - G j ω| ∂P) +
    ((δ / 2 : ℝ≥0) : ℝ≥0∞))) ?_ ?_
  · refine le_trans (lintegral_mono_ae hpt) ?_
    rw [lintegral_add_left ha, lintegral_add_right _ hc]
    refine add_le_add (by
      exact regularizedGMC_lintegral_test_eq_reference P X hX Xc hXc γ r _ hfh ▸ happrox) (add_le_add (le_iSup (fun j => ∫⁻ ω, ENNReal.ofReal |F r j ω - G j ω| ∂P) i) ?_)
    trans ∫⁻ x, ENNReal.ofReal |h x - f x| ∂gmcReferenceMeasure
    · refine le_of_eq_of_le ?_ (isGMCOf_lintegral_le P X hX γ hγ2.1 hγ2.2 _ hM _ hhf)
      apply lintegral_congr_ae
      filter_upwards [hMN] with ω hω
      rw [hω]
    refine le_of_eq_of_le ?_ happrox
    apply lintegral_congr
    intro x
    rw [abs_sub_comm]
  rw [add_comm, add_assoc, ← ENNReal.coe_add, add_halves]

end DOZZ.Proofs

/-! ### Fixed-cutoff continuity in the charge

At a fixed cutoff, admissible cutoff integrals are continuous in the charge in `L¹(P)`.

The Wick weights `exp (γ Z - γ² v / 2)` of a centered Gaussian `Z` with variance `v` are dominated,
for charges near `γ₀`, by `2 (exp (c Z) + exp (-c Z))`, whose expectation is finite by Wick
normalization; dominated convergence in the sample and then in the point gives continuity. -/

open MeasureTheory _root_.ProbabilityTheory Filter Topology _root_.Set
open scoped _root_.ENNReal _root_.NNReal

namespace DOZZ.Assembly

open DOZZ.Proofs

/-- The Gaussian exponential moments of one admissible coordinate are finite. -/
theorem admissible_lintegral_exp_mul_ne_top
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (U : Set ℂ) (dens : ℂ → ℝ) (ε₀ : ℝ)
    (Y : Ω → ℝ → ℂ → ℝ)
    (hY : IsAdmissibleLogRegularization P U dens ε₀ Y) (ε : ℝ) (hε : 0 < ε) (hεcut : ε ≤ ε₀)
    (x : ℂ) (t : ℝ) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (t * Y ω ε x)) ∂P ≠ ⊤ := by
  conv_lhs => rhs; equals fun ω =>
    ENNReal.ofReal (Real.exp (t ^ 2 / 2 * gaussianVariance P (fun ω => Y ω ε x))) *
      admissibleLogWickWeight P Y t ε x ω =>
    funext ω
    unfold admissibleLogWickWeight
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    congr 2
    ring
  rw [lintegral_const_mul _ (admissibleLogWickWeight_measurable_sample P U dens ε₀ Y hY t ε x),
    lintegral_admissibleLogWickWeight P U dens ε₀ Y hY t ε hε hεcut x, mul_one]
  exact ENNReal.ofReal_ne_top

/-- The Wick weight at one point is continuous in the charge in `L¹(P)`. -/
theorem admissible_wick_weight_L1_continuous
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (U : Set ℂ) (dens : ℂ → ℝ) (ε₀ : ℝ)
    (Y : Ω → ℝ → ℂ → ℝ)
    (hY : IsAdmissibleLogRegularization P U dens ε₀ Y) (ε : ℝ) (hε : 0 < ε) (hεcut : ε ≤ ε₀)
    (x : ℂ) (γ₀ : ℝ) :
    Tendsto (fun γ => ∫⁻ ω, ENNReal.ofReal
        |Real.exp (γ * Y ω ε x - γ ^ 2 / 2 * ∫ ω', Y ω' ε x ^ 2 ∂P) -
          Real.exp (γ₀ * Y ω ε x - γ₀ ^ 2 / 2 * ∫ ω', Y ω' ε x ^ 2 ∂P)| ∂P)
      (𝓝 γ₀) (𝓝 0) := by
  set v : ℝ := ∫ ω', Y ω' ε x ^ 2 ∂P with hvdef
  have hv : 0 ≤ v := integral_nonneg fun ω => sq_nonneg _
  set c : ℝ := |γ₀| + 1 with hcdef
  have hZ := admissible_field_measurable_sample P U dens ε₀ Y hY ε x
  let bound : Ω → ℝ≥0∞ := fun ω => 2 * (ENNReal.ofReal (Real.exp (c * Y ω ε x)) +
    ENNReal.ofReal (Real.exp (-c * Y ω ε x)))
  have hweight_le (t z : ℝ) (ht : |t| ≤ c) :
      Real.exp (t * z - t ^ 2 / 2 * v) ≤ Real.exp (c * z) + Real.exp (-c * z) := by
    refine le_trans (Real.exp_le_exp.mpr ?_) (by
      have hle : t * z ≤ c * |z| := by
        refine le_trans (le_abs_self _) ?_
        simpa using mul_le_mul_of_nonneg_right ht (abs_nonneg _)
      rcases le_total 0 z with hz | hz
      · rw [abs_of_nonneg hz] at hle
        exact (Real.exp_le_exp.mpr hle).trans (le_add_of_nonneg_right (Real.exp_pos _).le)
      · rw [abs_of_nonpos hz] at hle
        have : t * z ≤ -c * z := by linarith
        exact (Real.exp_le_exp.mpr this).trans (le_add_of_nonneg_left (Real.exp_pos _).le))
    have : 0 ≤ t ^ 2 / 2 * v := by positivity
    linarith
  conv => arg 3; equals 𝓝 (∫⁻ _ : Ω, (0 : ℝ≥0∞) ∂P) => simp
  apply tendsto_lintegral_filter_of_dominated_convergence bound
  · filter_upwards [] with γ
    fun_prop
  · have hball : ∀ᶠ γ in 𝓝 γ₀, |γ| ≤ c := by
      filter_upwards [Metric.ball_mem_nhds γ₀ one_pos] with γ hγ
      rw [Metric.mem_ball, Real.dist_eq] at hγ
      have := abs_sub_abs_le_abs_sub γ γ₀
      linarith
    filter_upwards [hball] with γ hγ
    filter_upwards [] with ω
    have hγ₀c : |γ₀| ≤ c := by linarith
    have h1 := hweight_le γ (Y ω ε x) hγ
    have h2 := hweight_le γ₀ (Y ω ε x) hγ₀c
    refine le_of_le_of_eq (b := ENNReal.ofReal (2 * (Real.exp (c * Y ω ε x) + Real.exp (-c * Y ω ε x)))) ?_ ?_
    · exact ENNReal.ofReal_le_ofReal (by
        rw [abs_le]
        constructor <;> linarith [Real.exp_pos (γ * Y ω ε x - γ ^ 2 / 2 * v),
          Real.exp_pos (γ₀ * Y ω ε x - γ₀ ^ 2 / 2 * v)])
    rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_add (Real.exp_pos _).le
      (Real.exp_pos _).le, ENNReal.ofReal_ofNat]
  · have h1 := admissible_lintegral_exp_mul_ne_top P U dens ε₀ Y hY ε hε hεcut x c
    have h2 := admissible_lintegral_exp_mul_ne_top P U dens ε₀ Y hY ε hε hεcut x (-c)
    have hm1 : Measurable (fun ω => ENNReal.ofReal (Real.exp (c * Y ω ε x))) :=
      ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (hZ.const_mul c))
    have hm2 : Measurable (fun ω => ENNReal.ofReal (Real.exp (-c * Y ω ε x))) :=
      ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (hZ.const_mul _))
    have hm12 : Measurable (fun ω => ENNReal.ofReal (Real.exp (c * Y ω ε x)) +
        ENNReal.ofReal (Real.exp (-c * Y ω ε x))) := hm1.add hm2
    rw [lintegral_const_mul _ hm12, lintegral_add_left hm1]
    finiteness
  · filter_upwards [] with ω
    have hcont : Continuous (fun γ => ENNReal.ofReal
        |Real.exp (γ * Y ω ε x - γ ^ 2 / 2 * v) - Real.exp (γ₀ * Y ω ε x - γ₀ ^ 2 / 2 * v)|) :=
      ENNReal.continuous_ofReal.comp (by fun_prop)
    simpa using hcont.tendsto γ₀

end DOZZ.Assembly

/-! ### `L¹` continuity in the charge

`L¹` continuity of circle GMC masses in the charge, for bounded continuous tests.

A bounded continuous test splits into a compactly supported part and a tail. The tail is
uniformly small by the intensity bound and the reference tail. For the compact part, cutoff
masses converge uniformly on a compact charge neighbourhood, and at a fixed cutoff they depend
continuously on the charge in `L¹`. -/

open MeasureTheory _root_.ProbabilityTheory Filter Topology TopologicalSpace _root_.Set
open scoped Distributions _root_.ENNReal _root_.NNReal

namespace DOZZ.Assembly

open DOZZ.Proofs

/-- The triangle inequality for expected absolute differences of almost everywhere measurable
real random variables. -/
theorem lintegral_ofReal_abs_sub_le_add
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (U V W : Ω → ℝ)
    (hU : AEMeasurable U P) (hV : AEMeasurable V P) :
    ∫⁻ ω, ENNReal.ofReal |U ω - W ω| ∂P ≤
      ∫⁻ ω, ENNReal.ofReal |U ω - V ω| ∂P + ∫⁻ ω, ENNReal.ofReal |V ω - W ω| ∂P := by
  have hUV : AEMeasurable (fun ω => ENNReal.ofReal |U ω - V ω|) P :=
    ENNReal.measurable_ofReal.comp_aemeasurable (continuous_abs.measurable.comp_aemeasurable
      (hU.sub hV))
  rw [← lintegral_add_left' hUV]
  apply lintegral_mono
  intro ω
  beta_reduce
  rw [← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  grind

end DOZZ.Assembly

namespace DOZZ.Proofs

open DOZZ.Assembly

end DOZZ.Proofs

end
