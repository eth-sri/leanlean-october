module

public import DOZZ.GMC.Assembly.CutoffCauchy
import DOZZ.GMC.SharpMoments.SeibergWeight
import DOZZ.GMC.Moments.InversionKernelLaw
import DOZZ.GMC.FieldGaussianCommonScalar
import Mathlib.Analysis.Complex.Tietze
import Mathlib.MeasureTheory.Measure.Prod
public import DOZZ.GMC.FieldChaosConstantTrickConcave
public import DOZZ.GMC.Assembly.KernelCauchy
public import DOZZ.GMC.Assembly.KernelTail
public import DOZZ.GMC.FiniteGaussianExponentialIntegrability
public import DOZZ.Statements.Complex.ComplexPolydisc
public import DOZZ.Statements.FourPoint.FourPointT
public import DOZZ.Statements.FourPoint.FourPointSExp

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace DOZZ.Assembly

/-- The real cutoff test integral of an admissible regularization against a real test. -/
def admissibleCutoffIntegral {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (U : Set ℂ) (dens : ℂ → ℝ) (Y : Ω → ℝ → ℂ → ℝ) (g r : ℝ) (f : ℂ → ℝ) (ω : Ω) : ℝ :=
  ∫ x, f x * Real.exp (g * Y ω (Real.exp (-r)) x - g ^ 2 / 2 *
    ∫ ω', Y ω' (Real.exp (-r)) x ^ 2 ∂P) ∂logRegularizationReference U dens

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {U : Set ℂ}
  {dens : ℂ → ℝ} {ε₀ : ℝ} {Y : Ω → ℝ → ℂ → ℝ} (hY : IsAdmissibleLogRegularization P U dens ε₀ Y)
  (K : Set ℂ) (hK : IsCompact K) (g L₁ : ℝ) (hKU : K ⊆ U) (r : ℝ) (ω : Ω) (L₂ : ℝ)
  (hr : Real.exp (-r) ≤ ε₀) {ε : ℝ} (L : ℝ) {f : ℂ → ℝ} (hf : Measurable f) (x : ℂ) (hε : 0 < ε)

omit [IsProbabilityMeasure P] in
/-- The Wick exponential in the cutoff integrand is the admissible Wick weight. -/
theorem ofReal_exp_eq_admissibleLogWickWeight :
    ENNReal.ofReal (Real.exp (g * Y ω ε x - g ^ 2 / 2 * ∫ ω', Y ω' ε x ^ 2 ∂P)) =
      Proofs.admissibleLogWickWeight P Y g ε x ω := by
  unfold Proofs.admissibleLogWickWeight gaussianVariance gaussianCovariance
  ring_nf

include hY hf in
/-- The cutoff integrand is measurable in the point. -/
theorem admissibleCutoff_integrand_measurable :
    Measurable  fun x => f x * Real.exp (g * Y ω (Real.exp (-r)) x - g ^ 2 / 2 *
      ∫ ω', Y ω' (Real.exp (-r)) x ^ 2 ∂P)  := by
  have hv := Proofs.admissibleLogRegularization_variance_measurable P hY (Real.exp (-r))
  have hv' : Measurable  fun x => ∫ ω', Y ω' (Real.exp (-r)) x ^ 2 ∂P  := by
    rw [show (fun x => ∫ ω', Y .. ^ 2 ∂P) =
        fun x => gaussianVariance P  fun ω => Y ω (Real.exp (-r)) x  by
        funext x
        unfold gaussianVariance gaussianCovariance
        ring_nf]; assumption
  have hfield : Measurable  fun x : ℂ => Y ω (Real.exp (-r)) x  :=
    (hY.measurableAtScale _).comp (measurable_const.prodMk measurable_id)
  fun_prop

omit [IsProbabilityMeasure P] in
/-- For a nonnegative test vanishing off the chart, the extended cutoff integral is the chart
mass. -/
theorem lintegral_cutoff_integrand_eq_chartMass (hf0 : ∀ x, 0 ≤ f x) (hfK : ∀ x ∉ K, f x = 0) :
    ∫⁻ x, ENNReal.ofReal (f x * Real.exp (g * Y ω (Real.exp (-r)) x - g ^ 2 / 2 *
        ∫ ω', Y ω' (Real.exp (-r)) x ^ 2 ∂P)) ∂logRegularizationReference U dens =
      chartMass P U dens K Y g r f ω := by
  rw [← setLIntegral_eq_of_support_subset ]
  · apply lintegral_congr
    grind [ENNReal.ofReal_mul, ofReal_exp_eq_admissibleLogWickWeight, Set.indicator_of_mem]
  · intro x hx
    by_contra hxK
    simp_all

include hY hf in
/-- For a nonnegative test vanishing off the chart, the real cutoff integral is the real part of
the chart mass. -/
theorem admissibleCutoffIntegral_eq_toReal_chartMass (hf0 : ∀ x, 0 ≤ f x) (hfK : ∀ x ∉ K, f x = 0) :
    admissibleCutoffIntegral P U dens Y g r f ω = (chartMass P U dens K Y g r f ω).toReal := by
  unfold admissibleCutoffIntegral
  rw [integral_eq_lintegral_of_nonneg_ae
    (ae_of_all _ fun x => mul_nonneg (hf0 x) (by positivity))
    (admissibleCutoff_integrand_measurable hY g r ω hf).aestronglyMeasurable,
    lintegral_cutoff_integrand_eq_chartMass     K g r ω hf0 hfK]

include hY hε in
/-- The admissible Wick weight has expectation one at every admissible cutoff. -/
theorem lintegral_admissibleLogWickWeight (hεcut : ε ≤ ε₀) :
    ∫⁻ ω, Proofs.admissibleLogWickWeight P Y g ε x ω ∂P = 1 := by
  let q : Fin 1 → ℝ × ℂ := fun _ => (ε, x)
  let V : Ω → Fin 1 → ℝ := fun ω _ => (if true then Y else Y) ω ε x
  exact Proofs.wick_exponential_lintegral_expectation (P := P) (Z := V) (by
      cases true with
      | false => exact hY.gaussian 1 q (by grind)
      | true => exact hY.gaussian 1 q (by grind)) 0 g

include hY hf hr in
/-- The expected chart mass of a test with values in `[0, L]` is at most `L` times the reference
mass of the chart. -/
theorem lintegral_chartMass_le (hfL : ∀ x, f x ≤ L) :
    ∫⁻ ω, chartMass P U dens K Y g r f ω ∂P ≤
      ENNReal.ofReal L * logRegularizationReference U dens K := by
  unfold chartMass wickEventMass
  rw [lintegral_lintegral_swap (wickEventMass_integrand_measurable hY g r MeasurableSet.univ hf).aemeasurable]
  exact (Eq.trans_le (by
apply lintegral_congr
intro x
simp
rw [lintegral_const_mul _ (admissibleLogWickWeight_measurable_sample hY _ x g), lintegral_admissibleLogWickWeight hY g x (Real.exp_pos _) hr,
mul_one]) (lintegral_mono fun x => ENNReal.ofReal_le_ofReal (hfL x))).trans_eq (by simp)

/-- The real distance of two real parts is at most the symmetric extended difference. -/
theorem ofReal_abs_toReal_sub_le_ennDist {x y : ℝ≥0∞} :
    ENNReal.ofReal |x.toReal - y.toReal| ≤ ennDist x y := by
  by_cases hx : x = ⊤
  · subst hx
    by_cases hy : y = ⊤
    · subst hy; simp
    simp [ennDist, ENNReal.top_sub hy]
  by_cases hy : y = ⊤
  · subst hy; simp [ennDist, ENNReal.top_sub hx]
  rw [ennDist_eq_ofReal_abs hx hy]

include hY hf hr hK hKU in
/-- A signed test vanishing off the chart has an almost surely integrable cutoff integrand. -/
theorem admissibleCutoff_integrand_integrable_ae (hfL : ∀ x, |f x| ≤ L) (hfK : ∀ x ∉ K, f x = 0) :
    ∀ᵐ ω ∂P, Integrable (fun x => f x * Real.exp (g * Y ω (Real.exp (-r)) x - g ^ 2 / 2 *
      ∫ ω', Y ω' (Real.exp (-r)) x ^ 2 ∂P)) (logRegularizationReference U dens) := by
  have habs  := continuous_abs.measurable.comp hf
  filter_upwards [(ae_lt_top (wickEventMass_measurable hY g r MeasurableSet.univ habs) (ne_top_of_le_ne_top
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Proofs.admissible_logRegularization_reference_measure_ne_top hY hK hKU)) (lintegral_chartMass_le hY K g r hr L habs hfL)))] with ω hω
  refine ⟨(admissibleCutoff_integrand_measurable hY g r ω hf).aestronglyMeasurable,
    ?_⟩
  unfold HasFiniteIntegral
  rw [show (fun x => ‖f x * Real.exp _‖ₑ) = fun x => ENNReal.ofReal (|f x| *
      Real.exp (g * Y ω (Real.exp (-r)) x - g ^ 2 / 2 * ∫ ω', Y ω' (Real.exp (-r)) x ^ 2 ∂P)) by
      simp [← ofReal_norm], lintegral_cutoff_integrand_eq_chartMass     K g r ω (fun x => abs_nonneg _) fun x hx => by grind]
  assumption

include hY hε hK hKU in
/-- Real cutoff integrals of signed tests bounded by `L` and supported in a compact chart are
uniformly Cauchy in `L¹(P)` over a compact set of subcritical charges. -/
theorem admissibleCutoffIntegral_L1_uniform_cauchy {I : Set ℝ} (hI : IsCompact I) (hI2 : I ⊆ Ioo 0 2) :
    ∃ R , ∀ r s , R ≤ r → R ≤ s → ∀ g ∈ I, ∀ f , Measurable f →
      (∀ x, |f x| ≤ L) → (∀ x ∉ K, f x = 0) →
      ∫⁻ ω, ENNReal.ofReal |admissibleCutoffIntegral P U dens Y g r f ω -
        admissibleCutoffIntegral P U dens Y g s f ω| ∂P < ENNReal.ofReal ε := by
  set L' := max L 0 with hL'def
  obtain ⟨R₁, hR₁⟩ := (show ∃ R : ℝ, ∀ r s : ℝ, R ≤ r → R ≤ s → ∀ g ∈ I, ∀ f : ℂ → ℝ, Measurable f → (∀ x, 0 ≤ f x) → (∀ x, f x ≤ L') → ∫⁻ ω, ennDist (chartMass P U dens K Y g r f ω) (chartMass P U dens K Y g s f ω) ∂P < ENNReal.ofReal (ε / 2) by
      classical
      have hloc (γ₀ : I) : ∃ δ : ℝ, 0 < δ ∧ ∃ a η κ : ℝ, 0 < γ₀ - δ ∧
γ₀ + δ < a ∧ a < 2 * (γ₀ - δ) ∧ 0 < η ∧ η < 1 ∧ 0 < κ ∧ κ < 2 ∧
∀ g ∈ Icc (γ₀ - δ) (γ₀ + δ),
g ^ 2 - ((1 - η) ^ 2 * (2 * g - a) ^ 2 / (2 * (1 + η))) ≤ κ := (by
            have hγ₀ := (hI2 γ₀.2).1
            obtain ⟨a, κ, η, hγa, ha2, hκ, hκ2, hη, hη1, hexp⟩ :=
              (show ∃ a κ η : ℝ, γ₀ < a ∧ a < 2 * γ₀ ∧ 0 < κ ∧ κ < 2 ∧ 0 < η ∧ η < 1 ∧ γ₀ ^ 2 - ((1 - η) ^ 2 * (2 * γ₀ - a) ^ 2 / (2 * (1 + η))) ≤ κ by
                obtain ⟨a, κ₀, hγa, ha2, hκeq, hκ₀pos, hκ₀lt⟩ :=
                  Proofs.exists_fixed_charge_barrier_parameters γ₀ hγ₀ (hI2 γ₀.2).2
                let κ  := (κ₀ + 2) / 2
                have hκ₀κ : κ₀ < κ := by grind
                let b  := 2 * γ₀ - a
                have hb : 0 < b := by positivity
                let gap  := κ - κ₀
                let η  := min (1 / 2) (gap / (3 * b ^ 2))
                have hηpos : 0 < η := by
                  positivity
                have hfrac : (3 * η - η ^ 2) / (2 * (1 + η)) ≤ 3 * η / 2 := by
                  rw [div_le_iff₀ (by positivity : 0 < 2 * (1 + η))]
                  nlinarith
                have hηerr : η * (3 * b ^ 2 / 2) ≤ gap / 2 := (mul_le_mul_of_nonneg_right (min_le_right _ _ : η ≤ gap / (3 * b ^ 2)) (by positivity)).trans_eq (by field_simp)
                have hidentity : γ₀ ^ 2 -
                     (1 - η) ^ 2 * b ^ 2 / (2 * (1 + η))  =
                      κ₀ + b ^ 2 * ((3 * η - η ^ 2) / (2 * (1 + η))) := by
                  grind
                refine ⟨a, κ, η, hγa, ha2, by positivity, by grind, hηpos, lt_of_le_of_lt (min_le_left _ _ : η ≤ 1 / 2) (by norm_num), ?_⟩
                nlinarith)
            set κ' : ℝ := (κ + 2) / 2 with hκ'def
            let φ : ℝ → ℝ := fun g => g ^ 2 -  (1 - η) ^ 2 * (2 * g - a) ^ 2 / (2 * (1 + η)) 
            have hφ : Continuous φ := by fun_prop
            let V  := {g | 0 < g} ∩ {g | g < a} ∩ {g | a < 2 * g} ∩ {g | φ g < κ'}
            obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp ((((isOpen_lt continuous_const continuous_id).inter
                                                             (isOpen_lt continuous_id continuous_const)).inter
                                                             (isOpen_lt continuous_const (continuous_const.mul continuous_id))).inter
                                                             (isOpen_lt hφ continuous_const)) γ₀ ⟨⟨⟨hγ₀, hγa⟩, ha2⟩, lt_of_le_of_lt hexp (by linarith)⟩
            have hmem g (hg : g ∈ Icc (γ₀ - ε / 2) (γ₀ + ε / 2)) : g ∈ V := by
              apply hball
              rw [Metric.mem_ball, Real.dist_eq, abs_lt]
              grind
            have hlo := hmem (γ₀ - ε / 2) ⟨le_rfl, by linarith⟩
            refine ⟨ε / 2, half_pos hε, a, η, κ', hlo.1.1.1, (hmem (γ₀ + ε / 2) ⟨by linarith, le_rfl⟩).1.1.2, hlo.1.2, hη, hη1,
              by positivity, by linarith, fun g hg => (hmem g hg).2.le⟩)
      choose δ hδ a η κ hlo hhi ha2 hη hη1 hκ hκ2 hexp using hloc
      have hR (γ₀ : I) : ∃ R , ∀ r s : ℝ, R ≤ r → R ≤ s →
∀ g ∈ Icc (γ₀ - δ γ₀) (γ₀ + δ γ₀), ∀ f : ℂ → ℝ, Measurable f →
(∀ x, 0 ≤ f x) → (∀ x, f x ≤ L') →
∫⁻ ω, ennDist (chartMass P U dens K Y g r f ω) (chartMass P U dens K Y g s f ω) ∂P <
ENNReal.ofReal (ε / 2) := chartMass_L1_uniform_cauchy_interval K hY hK (a γ₀) hKU (hlo γ₀) (by grind) (hhi γ₀) (ha2 γ₀) (hη γ₀) (hη1 γ₀) (hκ γ₀) (hκ2 γ₀) (by positivity) (ε / 2) (by linarith) (hexp γ₀)
      choose R hR using hR
      obtain ⟨t, ht⟩ := hI.elim_finite_subcover
        (fun γ₀  => Ioo (γ₀ - δ γ₀) (γ₀ + δ γ₀)) (fun _ => isOpen_Ioo)
        fun g hg => Set.mem_iUnion.mpr ⟨⟨g, hg⟩, by
         grind⟩
      refine ⟨∑ i ∈ t, |R i|, ?_⟩
      intro r s hr hs g hg f hf hf0 hfL
      obtain ⟨i, hi, hgi⟩ := Set.mem_iUnion₂.mp (ht hg)
      have hRi  :=
        (le_abs_self _).trans (Finset.single_le_sum (fun j _ => abs_nonneg (R j)) hi)
      exact hR i r s (hRi.trans hr) (hRi.trans hs) g ⟨hgi.1.le, hgi.2.le⟩ f hf hf0 hfL)
  refine ⟨max R₁ (-Real.log ε₀), ?_⟩
  intro r s hr hs g hg f hf hfL hfK
  have hcut t (ht : max R₁ (-Real.log ε₀) ≤ t) : Real.exp (-t) ≤ ε₀ := by
    have h1 : -Real.log ε₀ ≤ t := le_trans (by simp) ht
    exact (Real.exp_le_exp.mpr (by linarith)).trans_eq (Real.exp_log hY.cutoffPositive)
  let fp (x : ℂ) := max (f x) 0
  let fm (x : ℂ) := max (-f x) 0
  have hfp : Measurable fp := hf.max measurable_const
  have hfm : Measurable fm := hf.neg.max measurable_const
  have hfp0 x : 0 ≤ fp x := le_max_right _ _
  have hfm0 x : 0 ≤ fm x := le_max_right _ _
  have hfpL x : fp x ≤ L' := max_le_max ((le_abs_self _).trans (hfL x)) le_rfl
  have hfmL x : fm x ≤ L' := max_le_max ((neg_le_abs _).trans (hfL x)) le_rfl
  have hfpK : ∀ x ∉ K, fp x = 0 := fun x hx => by grind
  have hfmK : ∀ x ∉ K, fm x = 0 := fun x hx => by grind
  have hsplit x : f x = fp x - fm x := by
    grind
  have hdecomp t (ht : max R₁ (-Real.log ε₀) ≤ t) : ∀ᵐ ω ∂P,
      admissibleCutoffIntegral P U dens Y g t f ω =
        (chartMass P U dens K Y g t fp ω).toReal - (chartMass P U dens K Y g t fm ω).toReal := by
    filter_upwards [(admissibleCutoff_integrand_integrable_ae hY K hK g hKU t (hcut t ht) L' hfp (fun x => by grind) hfpK), (admissibleCutoff_integrand_integrable_ae hY K hK g hKU t (hcut t ht) L' hfm (fun x => by grind) hfmK)] with ω hp hm
    rw [← admissibleCutoffIntegral_eq_toReal_chartMass hY K g t ω hfp hfp0 hfpK,
      ← admissibleCutoffIntegral_eq_toReal_chartMass hY K g t ω hfm hfm0 hfmK]
    unfold admissibleCutoffIntegral
    rw [← integral_sub hp hm]
    grind
  have hR₁r  := le_trans (le_max_left _ _) hr
  have hR₁s  := le_trans (le_max_left _ _) hs
  have hmp t : Measurable (chartMass P U dens K Y g t fp) :=
    wickEventMass_measurable hY g t MeasurableSet.univ hfp
  calc _ < ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) := (lintegral_mono_ae (by
      filter_upwards [hdecomp r hr, hdecomp s hs] with ω hrω hsω
      rw [hrω, hsω]
      set a := (chartMass P U dens K Y g r fp ω).toReal
      set b := (chartMass P U dens K Y g r fm ω).toReal
      set c := (chartMass P U dens K Y g s fp ω).toReal
      set d := (chartMass P U dens K Y g s fm ω).toReal
      calc ENNReal.ofReal |a - b - (c - d)| ≤ ENNReal.ofReal (|a - c| + |b - d|) := by
            apply ENNReal.ofReal_le_ofReal
            exact Eq.trans_le (by ring_nf) (abs_sub _ _)
        _ ≤ _ := (ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)).trans_le (add_le_add (ofReal_abs_toReal_sub_le_ennDist)
       (ofReal_abs_toReal_sub_le_ennDist)))).trans_lt ((lintegral_add_left (by fun_prop) _).trans_lt (ENNReal.add_lt_add (hR₁ r s hR₁r hR₁s g hg fp hfp hfp0 hfpL)
(hR₁ r s hR₁r hR₁s g hg fm hfm hfm0 hfmL)))
    _ = ENNReal.ofReal ε := by
        rw [← ENNReal.ofReal_add (by linarith) (by linarith)]
        congr 1
        ring

/-- The cutoff integrand of a test. -/
abbrev cutoffIntegrand {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Y : Ω → ℝ → ℂ → ℝ) (g r : ℝ) (f : ℂ → ℝ) (ω : Ω) (x : ℂ) : ℝ :=
  f x * Real.exp (g * Y ω (Real.exp (-r)) x - g ^ 2 / 2 * ∫ ω', Y ω' (Real.exp (-r)) x ^ 2 ∂P)

/-- The chart mass of the constant test one. -/
abbrev chartUnitMass {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (U : Set ℂ) (dens : ℂ → ℝ) (K : Set ℂ) (Y : Ω → ℝ → ℂ → ℝ) (g r : ℝ) (ω : Ω) : ℝ≥0∞ :=
  chartMass P U dens K Y g r (fun _ => 1) ω

variable (hω : chartUnitMass P U dens K Y g r ω ≠ ⊤)

include hY hf hω

/-- With finite unit chart mass, every bounded Borel test supported in the chart has an
integrable cutoff integrand. -/
theorem cutoffIntegrand_integrable (hfL : ∀ x, |f x| ≤ L) (hfK : ∀ x ∉ K, f x = 0) :
    Integrable (cutoffIntegrand P Y g r f ω) (logRegularizationReference U dens) := by
  refine ⟨(admissibleCutoff_integrand_measurable hY g r ω hf).aestronglyMeasurable,
    ?_⟩
  unfold HasFiniteIntegral
  rw [show (fun x => ‖cutoffIntegrand P Y g r f ω x‖ₑ) = fun x => ENNReal.ofReal (|f x| *
      Real.exp (g * Y ω (Real.exp (-r)) x - g ^ 2 / 2 *
        ∫ ω', Y ω' (Real.exp (-r)) x ^ 2 ∂P)) by
      simp [← ofReal_norm], lintegral_cutoff_integrand_eq_chartMass     K g r ω (fun x => abs_nonneg _) fun x hx => by grind]
  have hle : chartMass P U dens K Y g r (fun x => |f x|) ω ≤
      ENNReal.ofReal L * chartUnitMass P U dens K Y g r ω := by
    unfold chartUnitMass chartMass wickEventMass
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_mono
    intro x
    beta_reduce
    rw [ENNReal.ofReal_one, one_mul, ← mul_assoc]
    bound
  grind [lt_of_le_of_lt, ENNReal.mul_lt_top, ENNReal.ofReal_lt_top]

omit hf

/-- Additivity of the cutoff integral in the test. -/
theorem admissibleCutoffIntegral_add {f₁ f₂ : ℂ → ℝ} (hf₁ : Measurable f₁) (hf₂ : Measurable f₂) (hf₁L : ∀ x, |f₁ x| ≤ L₁) (hf₂L : ∀ x, |f₂ x| ≤ L₂) (hf₁K : ∀ x ∉ K, f₁ x = 0) (hf₂K : ∀ x ∉ K, f₂ x = 0) :
    admissibleCutoffIntegral P U dens Y g r (fun x => f₁ x + f₂ x) ω =
      admissibleCutoffIntegral P U dens Y g r f₁ ω +
        admissibleCutoffIntegral P U dens Y g r f₂ ω := by
  unfold admissibleCutoffIntegral
  rw [← integral_add (cutoffIntegrand_integrable hY K g r ω L₁ hf₁ hω hf₁L hf₁K)
    (cutoffIntegrand_integrable hY K g r ω L₂ hf₂ hω hf₂L hf₂K)]
  grind

omit [IsProbabilityMeasure P] in
omit hY hω in
/-- Homogeneity of the cutoff integral in the test. -/
theorem admissibleCutoffIntegral_smul (c : ℝ) :
    admissibleCutoffIntegral P U dens Y g r (fun x => c * f x) ω =
      c * admissibleCutoffIntegral P U dens Y g r f ω := by
  grind [admissibleCutoffIntegral, integral_const_mul]

/-- Monotonicity of the cutoff integral in the test. -/
theorem admissibleCutoffIntegral_mono {f₁ f₂ : ℂ → ℝ} (hf₁ : Measurable f₁) (hf₂ : Measurable f₂) (hf₁L : ∀ x, |f₁ x| ≤ L₁) (hf₂L : ∀ x, |f₂ x| ≤ L₂) (hf₁K : ∀ x ∉ K, f₁ x = 0) (hf₂K : ∀ x ∉ K, f₂ x = 0) (hle : ∀ x, f₁ x ≤ f₂ x) :
    admissibleCutoffIntegral P U dens Y g r f₁ ω ≤
      admissibleCutoffIntegral P U dens Y g r f₂ ω := by
  apply integral_mono (cutoffIntegrand_integrable hY K g r ω L₁ hf₁ hω hf₁L hf₁K)
    (cutoffIntegrand_integrable hY K g r ω L₂ hf₂ hω hf₂L hf₂K)
  intro x
  bound

end DOZZ.Assembly
