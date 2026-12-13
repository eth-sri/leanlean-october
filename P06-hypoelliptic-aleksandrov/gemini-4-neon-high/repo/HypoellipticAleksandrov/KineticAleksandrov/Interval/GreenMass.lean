module

public import HypoellipticAleksandrov.KineticAleksandrov.Interval.KillingComparison
public import HypoellipticAleksandrov.KineticAleksandrov.Interval.BlockScaling
public import HypoellipticAleksandrov.KineticAleksandrov.Decay.FrequencyBlocksRadius
public import HypoellipticAleksandrov.KineticAleksandrov.Green.SlabFourierPremises
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

@[expose] public section
noncomputable section
namespace HypoellipticAleksandrov.KineticAleksandrov.Interval
open PDE Real
open HypoellipticAleksandrov.KineticAleksandrov.Green
open scoped ENNReal
open HypoellipticAleksandrov HypoellipticAleksandrov.KineticAleksandrov.Decay HypoellipticAleksandrov.KineticAleksandrov.SectionTwo MeasureTheory Set

/-- Full-block contractions imply exponential decay, including durations shorter than a block. -/
theorem interval_exponential_of_blocks {a c T q : ℝ}
    (K : MovingFiberKernel (oneDimensionalAxisBox a c) stationary)
    (hJ : MeasurableSet (oneDimensionalAxisBox a c))
    (hcomp : K.HasComposition hJ)
    (hcov : IsTranslationCovariantEvolution (oneDimensionalAxisBox a c) stationary hJ K)
    (hT : 0 < T) (hq : 0 < q) (hq1 : q ≤ 1) (ξ : Vec 1)
    (hsteps : ∀ (s : ℝ) (v : oneDimensionalAxisBox a c),
      TV (intervalFourierKernel K s (s + T) (le_add_of_nonneg_right hT.le) ξ v) ≤ q)
    (σ τ : ℝ) (hστ : σ ≤ τ) (v : oneDimensionalAxisBox a c) :
    TV (intervalFourierKernel K σ τ hστ ξ v) ≤
      q⁻¹ * exp (-(-log q / T) * (τ - σ)) := by
  let x := (τ - σ) / T
  have hx := div_nonneg (sub_nonneg.mpr hστ) hT.le
  have hk : (Nat.floor x : ℝ) * T ≤ τ - σ := by
    calc (Nat.floor x : ℝ) * T ≤ x * T :=
          mul_le_mul_of_nonneg_right (Nat.floor_le hx) hT.le
      _ = τ - σ := div_mul_cancel₀ _ hT.ne'
  have hstep : ∀ (s : ℝ) (w : oneDimensionalAxisBox a c),
      totalVariationNorm (intervalFourierKernel K s (s + T)
        (le_add_of_nonneg_right hT.le) ξ w) ≤ ENNReal.ofReal q := by
    intro s w
    have hf : totalVariationNorm (intervalFourierKernel K s (s + T)
        (le_add_of_nonneg_right hT.le) ξ w) ≠ ⊤ :=
      ne_of_lt ((intervalFourierKernel_totalVariation_le_one K _ _ _ ξ w).trans_lt
        ENNReal.one_lt_top)
    rw [← ENNReal.ofReal_toReal hf]
    exact ENNReal.ofReal_le_ofReal (hsteps s w)
  have hn := interval_natural_block_iteration K hJ hcomp hcov ξ hT hq.le hstep
    (Nat.floor x) σ τ hστ hk v
  have hr := ENNReal.toReal_mono (by simp) hn
  simp only [ENNReal.toReal_pow, ENNReal.toReal_ofReal hq.le] at hr
  have he := decay_power_exponential hq hT (τ - σ) 1
  simp only [mul_one] at he
  exact hr.trans ((decay_floor_power hq hq1).trans_eq he)

/-- Over a squared-length block the largest endpoint barrier is length independent. -/
theorem intervalHeat_squared_length {lam ℓ : ℝ} (hlam : 0 < lam) (hℓ : 0 < ℓ) :
    intervalHeat lam (ℓ ^ 2) (ℓ / 2) = intervalErf (1 / (4 * sqrt lam)) := by
  unfold intervalHeat
  rw [sqrt_mul hlam.le, sqrt_sq_eq_abs, abs_of_pos hℓ]
  congr 1
  field_simp
  ring

/-- Every Fourier mode contracts over one squared-length killing block. -/
theorem interval_killing_block
    (hH : HormanderHypoellipticityStatement)
    (hLE : LiebermanEllipsoidDirichletStatement)
    {lam Lam m Lb a c : ℝ} (hac : a < c)
    (B : CoefficientField 1) (b : Vec 1 → Vec 1)
    (hs : SourceSetting lam Lam m Lb (oneDimensionalAxisBox a c) B b)
    (hJ : MeasurableSet (oneDimensionalAxisBox a c))
    (S : TerminalOperatorFamily (oneDimensionalAxisBox a c) stationary)
    (K : MovingFiberKernel (oneDimensionalAxisBox a c) stationary)
    (hr : RealizesTerminalEvolution (oneDimensionalAxisBox a c) stationary hJ
      (zIndependentCoefficient B) b S K)
    (σ : ℝ) (ξ : Vec 1) (v : oneDimensionalAxisBox a c)
    (ht : σ ≤ σ + (c - a) ^ 2) :
    TV (intervalFourierKernel K σ (σ + (c - a) ^ 2) ht ξ v) ≤
      intervalErf (1 / (4 * sqrt lam)) := by
  have hlen := sub_pos.mpr hac
  have hT := sq_pos_of_pos hlen
  have hv : v.1 ∈ movingDomain (oneDimensionalAxisBox a c) stationary σ := by
    simpa using v.2
  have hp := (interval_evolution_clauses hH hLE hac B b hs hJ S K hr).2.1
  have htv := interval_fourier_tv_le_mass hJ K B hp σ (σ + (c - a) ^ 2) ht
    v.1 0 ξ hv _ (intervalFourierKernel_spec K _ _ ht ξ v)
  have hkill := interval_killing hH hLE hac B b hs hJ S K hr σ (σ + (c - a) ^ 2)
    (lt_add_of_pos_right σ hT) v.1 hv
  have he : σ + (c - a) ^ 2 - σ = (c - a) ^ 2 := by ring
  rw [he] at hkill
  have hd : min (v.1 0 - a) (c - v.1 0) ≤ (c - a) / 2 := by
    rcases le_total (v.1 0 - a) (c - v.1 0) with h | h
    · rw [min_eq_left h]; linarith
    · rw [min_eq_right h]; linarith
  have hm := intervalHeat_mono_distance hs.1.1 hT hd
  rw [intervalHeat_squared_length hs.1.1 hlen] at hm
  exact htv.trans (hkill.trans hm)

/-- The killing-block contraction factor belongs to `(0,1)`. -/
theorem interval_killing_factor {lam : ℝ} (hlam : 0 < lam) :
    0 < intervalErf (1 / (4 * sqrt lam)) ∧
      intervalErf (1 / (4 * sqrt lam)) < 1 := by
  have hx : 0 < 1 / (4 * sqrt lam) := by positivity
  refine ⟨?_, intervalErf_lt_one hx.le⟩
  rw [← intervalErf_zero]
  exact strictMono_intervalErf hx

/-- The frequency decay constants depend only on the structural source bounds. -/
theorem interval_frequency_decay
    (hH : HormanderHypoellipticityStatement)
    (hLE : LiebermanEllipsoidDirichletStatement)
    (lam Lam m Lb : ℝ) (hlam : 0 < lam) (hlamLam : lam ≤ Lam)
    (hm : 0 < m) (hmLb : m ≤ Lb) :
    ∃ C k : ℝ, 0 < C ∧ 0 < k ∧
      ∀ (a c : ℝ) (_hac : a < c) (B : CoefficientField 1) (b : Vec 1 → Vec 1),
      SourceSetting lam Lam m Lb (oneDimensionalAxisBox a c) B b →
      ∀ (hJ : MeasurableSet (oneDimensionalAxisBox a c))
      (S : TerminalOperatorFamily (oneDimensionalAxisBox a c) stationary)
      (K : MovingFiberKernel (oneDimensionalAxisBox a c) stationary),
      RealizesTerminalEvolution (oneDimensionalAxisBox a c) stationary hJ
        (zIndependentCoefficient B) b S K →
      ∀ (σ τ : ℝ) (hστ : σ ≤ τ) (ξ : Vec 1)
      (v : oneDimensionalAxisBox a c),
      TV (intervalFourierKernel K σ τ hστ ξ v) ≤
        C * exp (-k * (τ - σ) * vecEuclideanNorm ξ ^ (2 / 3 : ℝ)) := by
  obtain ⟨L, δ, hL, hδ, hδ1, hsteps⟩ := interval_frequency_blocks
    hH hLE lam Lam m Lb hlam hlamLam hm hmLb
  have hq := sub_pos.mpr hδ1
  obtain ⟨hC, hk⟩ := decay_constants hδ hδ1 hL
  refine ⟨(1 - δ)⁻¹, -log (1 - δ) / L, zero_lt_one.trans_le hC, hk, ?_⟩
  intro a c hac B b hs hJ S K hr σ τ hστ ξ v
  by_cases hξ : ξ = 0
  · subst ξ
    have htv := intervalFourierKernel_totalVariation_le_one K σ τ hστ 0 v
    have hr := ENNReal.toReal_mono ENNReal.one_ne_top htv
    simp only [ENNReal.toReal_one] at hr
    simpa only [vecEuclideanNorm, vecNormSq, vecDot, Pi.zero_apply,
      zero_mul, Finset.sum_const_zero, sqrt_zero,
      zero_rpow (by norm_num : (2 / 3 : ℝ) ≠ 0), mul_zero,
      exp_zero, mul_one] using hr.trans hC
  · have hN := frequency_norm_pos hξ
    let N := vecEuclideanNorm ξ ^ (2 / 3 : ℝ)
    have hNp : 0 < N := rpow_pos_of_pos hN _
    let T := L * vecEuclideanNorm ξ ^ (-(2 / 3 : ℝ))
    have hTdef : T = L / N := by
      dsimp [T, N]
      rw [rpow_neg hN.le]
      rfl
    have hT : 0 < T := by rw [hTdef]; exact div_pos hL hNp
    have hc := (interval_evolution_clauses hH hLE hac B b hs hJ S K hr).2.2
    have hb := interval_exponential_of_blocks K hJ hr.2.2.2 hc hT hq
      (by linarith only [hδ] : 1 - δ ≤ 1) ξ
      (fun s w => hsteps a c hac B b hs hJ S K hr ξ hξ s w
        (le_add_of_nonneg_right hT.le)) σ τ hστ v
    have he : -(-log (1 - δ) / T) * (τ - σ) =
        -(-log (1 - δ) / L) * (τ - σ) * N := by
      rw [hTdef]
      field_simp
    rw [he] at hb
    exact hb

/-- Zero-frequency total variation equals the positive scalar mass. -/
theorem interval_zero_tv_eq_mass {a c : ℝ}
    (hJ : MeasurableSet (oneDimensionalAxisBox a c))
    (K : MovingFiberKernel (oneDimensionalAxisBox a c) stationary)
    (B : CoefficientField 1)
    (hp : HasParabolicMarginalBundle (oneDimensionalAxisBox a c) stationary hJ
      (zIndependentCoefficient B) K)
    (σ τ : ℝ) (hστ : σ ≤ τ) (v : oneDimensionalAxisBox a c) :
    TV (intervalFourierKernel K σ τ hστ 0 v) =
      (P K hJ (scalarQuery σ τ hστ v.1
        (by simpa only [movingDomain_stationary] using v.2))).real univ := by
  let q : EvolutionQuery (oneDimensionalAxisBox a c) stationary := movingQuery σ τ hστ v.1 0
    (by simpa only [movingDomain_stationary] using v.2)
  have hm : K.firstMarginal q univ = K.master q univ := by
    rw [MovingFiberKernel.firstMarginal, ProbabilityTheory.Kernel.fst_apply,
      Measure.map_apply measurable_fst MeasurableSet.univ, preimage_univ]
  have : IsFiniteMeasure (K.firstMarginal q) :=
    ⟨by rw [hm]; exact (K.mass_le_one q).trans_lt ENNReal.one_lt_top⟩
  rw [intervalFourierKernel_zero]
  change (((K.firstMarginal q).withDensityᵥ (fun _ => (1 : ℂ))).variation univ).toReal = _
  rw [Measure.variation_withDensityᵥ (integrable_const (1 : ℂ))]
  simp only [enorm_one]
  change (((K.firstMarginal q).withDensity 1) univ).toReal = _
  rw [withDensity_one, hm]
  unfold Measure.real
  rw [interval_parabolic_mass_eq_master hJ K B hp σ τ hστ v.1 0]

section
variable (hH : HormanderHypoellipticityStatement) (hLE : LiebermanEllipsoidDirichletStatement) (lam Lam m Lb length : ℝ) (hlam : 0 < lam) (hlength : 0 < length)
include hH hLE hlam hlength

/-- The scalar mass has the source killing decay with the exact squared-length rate. -/
theorem interval_mass_decay :
    ∃ C k : ℝ, 0 < C ∧ 0 < k ∧
      ∀ (a c : ℝ) (_hac : a < c) (B : CoefficientField 1) (b : Vec 1 → Vec 1),
      SourceSetting lam Lam m Lb (oneDimensionalAxisBox a c) B b →
      ∀ (hJ : MeasurableSet (oneDimensionalAxisBox a c))
      (S : TerminalOperatorFamily (oneDimensionalAxisBox a c) stationary)
      (K : MovingFiberKernel (oneDimensionalAxisBox a c) stationary),
      RealizesTerminalEvolution (oneDimensionalAxisBox a c) stationary hJ
        (zIndependentCoefficient B) b S K →
      c - a = length → ∀ (σ τ : ℝ) (hστ : σ ≤ τ) (v : oneDimensionalAxisBox a c),
      (P K hJ (scalarQuery σ τ hστ v.1
        (by simpa only [movingDomain_stationary] using v.2))).real univ ≤
        C * exp (-k * (τ - σ)) := by
  let q := intervalErf (1 / (4 * sqrt lam))
  obtain ⟨hq, hq1⟩ := interval_killing_factor hlam
  have hT := sq_pos_of_pos hlength
  refine ⟨q⁻¹, -log q / length ^ 2, inv_pos.mpr hq,
    div_pos (neg_pos.mpr (log_neg hq hq1)) hT, ?_⟩
  intro a c hac B b hs hJ S K hr hlen σ τ hστ v
  obtain ⟨_hm, hp, hc⟩ := interval_evolution_clauses hH hLE hac B b hs hJ S K hr
  rw [← interval_zero_tv_eq_mass hJ K B hp σ τ hστ v]
  apply interval_exponential_of_blocks K hJ hr.2.2.2 hc hT hq hq1.le 0
  intro s w
  have h := interval_killing_block hH hLE hac B b hs hJ S K hr s 0 w
    (le_add_of_nonneg_right (sq_nonneg (c - a)))
  simpa only [hlen] using h

/-- Every Fourier mode inherits the scalar killing rate, including zero frequency. -/
theorem interval_fourier_killing_decay :
    ∃ C k : ℝ, 0 < C ∧ 0 < k ∧
      ∀ (a c : ℝ) (_hac : a < c) (B : CoefficientField 1) (b : Vec 1 → Vec 1),
      SourceSetting lam Lam m Lb (oneDimensionalAxisBox a c) B b →
      ∀ (hJ : MeasurableSet (oneDimensionalAxisBox a c))
      (S : TerminalOperatorFamily (oneDimensionalAxisBox a c) stationary)
      (K : MovingFiberKernel (oneDimensionalAxisBox a c) stationary),
      RealizesTerminalEvolution (oneDimensionalAxisBox a c) stationary hJ
        (zIndependentCoefficient B) b S K →
      c - a = length → ∀ (σ τ : ℝ) (hστ : σ ≤ τ) (ξ : Vec 1)
      (v : oneDimensionalAxisBox a c),
      TV (intervalFourierKernel K σ τ hστ ξ v) ≤ C * exp (-k * (τ - σ)) := by
  obtain ⟨C, k, hC, hk, hmass⟩ := interval_mass_decay hH hLE
    lam Lam m Lb length hlam hlength
  refine ⟨C, k, hC, hk, ?_⟩
  intro a c hac B b hs hJ S K hr hlen σ τ hστ ξ v
  have hp := (interval_evolution_clauses hH hLE hac B b hs hJ S K hr).2.1
  exact (interval_fourier_tv_le_mass hJ K B hp σ τ hστ v.1 0 ξ
    (by simpa only [movingDomain_stationary] using v.2) _
    (intervalFourierKernel_spec K σ τ hστ ξ v)).trans
    (hmass a c hac B b hs hJ S K hr hlen σ τ hστ v)

end

/-- Real bounds for the two factors imply a real product bound for composition. -/
theorem interval_composition_real_bound {a c F G : ℝ}
    (K : MovingFiberKernel (oneDimensionalAxisBox a c) stationary)
    (hJ : MeasurableSet (oneDimensionalAxisBox a c))
    (hcomp : K.HasComposition hJ)
    (hcov : IsTranslationCovariantEvolution (oneDimensionalAxisBox a c) stationary hJ K)
    (σ r τ : ℝ) (hσr : σ ≤ r) (hrτ : r ≤ τ) (ξ : Vec 1)
    (v : oneDimensionalAxisBox a c) (hF : 0 ≤ F) (hG : 0 ≤ G)
    (hhead : TV (intervalFourierKernel K σ r hσr ξ v) ≤ F)
    (htail : ∀ w : oneDimensionalAxisBox a c,
      TV (intervalFourierKernel K r τ hrτ ξ w) ≤ G) :
    TV (intervalFourierKernel K σ τ (hσr.trans hrτ) ξ v) ≤ F * G := by
  have hfinite : ∀ s t hst w,
      totalVariationNorm (intervalFourierKernel K s t hst ξ w) ≠ ⊤ :=
    fun s t hst w => ne_of_lt
      ((intervalFourierKernel_totalVariation_le_one K s t hst ξ w).trans_lt
        ENNReal.one_lt_top)
  have hhead' : totalVariationNorm (intervalFourierKernel K σ r hσr ξ v) ≤
      ENNReal.ofReal F := by
    rw [← ENNReal.ofReal_toReal (hfinite σ r hσr v)]
    exact ENNReal.ofReal_le_ofReal hhead
  have htail' : (⨆ w : oneDimensionalAxisBox a c,
      totalVariationNorm (intervalFourierKernel K r τ hrτ ξ w)) ≤ ENNReal.ofReal G := by
    apply iSup_le
    intro w
    rw [← ENNReal.ofReal_toReal (hfinite r τ hrτ w)]
    exact ENNReal.ofReal_le_ofReal (htail w)
  have h := (intervalFourierKernel_totalVariation_composition K hJ hcomp hcov
    σ r τ hσr hrτ ξ v).trans (mul_le_mul' hhead' htail')
  have ht := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) h
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal hF,
    ENNReal.toReal_ofReal hG] using ht

/-- The case-I decay estimate, conditional only on Hörmander's theorem and Lieberman's Theorem 5.14.
-/
theorem interval_fourier_decay
    (hH : HormanderHypoellipticityStatement)
    (hLE : LiebermanEllipsoidDirichletStatement)
    (lam Lam m Lb length : ℝ) (hlam : 0 < lam) (hlamLam : lam ≤ Lam)
    (hm : 0 < m) (hmLb : m ≤ Lb) (hlength : 0 < length) :
    ∃ C k : ℝ, 0 < C ∧ 0 < k ∧
      ∀ (a c : ℝ) (_hac : a < c) (B : CoefficientField 1) (b : Vec 1 → Vec 1),
      SourceSetting lam Lam m Lb (oneDimensionalAxisBox a c) B b →
      ∀ (hJ : MeasurableSet (oneDimensionalAxisBox a c))
      (S : TerminalOperatorFamily (oneDimensionalAxisBox a c) stationary)
      (K : MovingFiberKernel (oneDimensionalAxisBox a c) stationary),
      RealizesTerminalEvolution (oneDimensionalAxisBox a c) stationary hJ
        (zIndependentCoefficient B) b S K →
      c - a = length → ∀ (σ τ : ℝ) (hστ : σ ≤ τ) (v ξ : Vec 1)
      (hv : v ∈ movingDomain (oneDimensionalAxisBox a c) stationary σ)
      (ν : ComplexMeasure (Vec 1)),
      IsFourierProjection K (movingQuery σ τ hστ v 0 hv) ξ ν →
      TV ν ≤ C * exp (-k * (τ - σ) *
        (1 + vecEuclideanNorm ξ ^ (2 / 3 : ℝ))) := by
  obtain ⟨C₁, k₁, hC₁, hk₁, hfreq⟩ := interval_frequency_decay
    hH hLE lam Lam m Lb hlam hlamLam hm hmLb
  obtain ⟨C₂, k₂, hC₂, hk₂, hkill⟩ := interval_fourier_killing_decay
    hH hLE lam Lam m Lb length hlam hlength
  let k := min k₁ k₂ / 2
  have hk : 0 < k := div_pos (lt_min hk₁ hk₂) (by norm_num)
  refine ⟨C₁ * C₂, k, mul_pos hC₁ hC₂, hk, ?_⟩
  intro a c hac B b hs hJ S K hr hlen σ τ hστ v ξ hv ν hν
  let w : oneDimensionalAxisBox a c :=
    ⟨v, by simpa only [movingDomain_stationary] using hv⟩
  have heq : ν = intervalFourierKernel K σ τ hστ ξ w := by
    apply VectorMeasure.ext
    intro E hE
    exact (hν E hE).trans ((intervalFourierKernel_spec K σ τ hστ ξ w E hE).symm)
  rw [heq]
  let r := (σ + τ) / 2
  have hσr : σ ≤ r := by dsimp [r]; linarith only [hστ]
  have hrτ : r ≤ τ := by dsimp [r]; linarith only [hστ]
  have hc := (interval_evolution_clauses hH hLE hac B b hs hJ S K hr).2.2
  have hb := interval_composition_real_bound K hJ hr.2.2.2 hc σ r τ hσr hrτ ξ w
    (mul_pos hC₁ (exp_pos _)).le (mul_pos hC₂ (exp_pos _)).le
    (hfreq a c hac B b hs hJ S K hr σ r hσr ξ w)
    (fun w' => hkill a c hac B b hs hJ S K hr hlen r τ hrτ ξ w')
  have hexp : -k₁ * (r - σ) * vecEuclideanNorm ξ ^ (2 / 3 : ℝ) +
      -k₂ * (τ - r) ≤ -k * (τ - σ) *
        (1 + vecEuclideanNorm ξ ^ (2 / 3 : ℝ)) := by
    have hN : 0 ≤ vecEuclideanNorm ξ ^ (2 / 3 : ℝ) := rpow_nonneg
      (by unfold vecEuclideanNorm; exact sqrt_nonneg _) _
    have htime : 0 ≤ τ - σ := sub_nonneg.mpr hστ
    have h1 := mul_le_mul_of_nonneg_right (min_le_left k₁ k₂)
      (mul_nonneg htime hN)
    have h2 := mul_le_mul_of_nonneg_right (min_le_right k₁ k₂) htime
    dsimp only [r, k]
    nlinarith only [h1, h2]
  have hmul :
      (C₁ * exp (-k₁ * (r - σ) * vecEuclideanNorm ξ ^ (2 / 3 : ℝ))) *
        (C₂ * exp (-k₂ * (τ - r))) =
      (C₁ * C₂) * exp (-k₁ * (r - σ) * vecEuclideanNorm ξ ^ (2 / 3 : ℝ) +
        -k₂ * (τ - r)) := by rw [exp_add]; ring
  rw [hmul] at hb
  exact hb.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr hexp)
    (mul_pos hC₁ hC₂).le)

/-- The exponentially killed time profile has exact elapsed integral `1/k`. -/
theorem lintegral_interval_killing_profile {k : ℝ} (hk : 0 < k) :
    (∫⁻ t : ElapsedTime ⊤, ENNReal.ofReal (exp (-k * t.1))
      ∂elapsedVolume ⊤) = ENNReal.ofReal k⁻¹ := by
  rw [lintegral_elapsed_top (fun t : ℝ => ENNReal.ofReal (exp (-k * t)))]
  rw [← ofReal_integral_eq_lintegral_ofReal
    (integrableOn_exp_mul_Ioi (neg_neg_of_pos hk) 0)
    (Filter.Eventually.of_forall fun t => (exp_pos _).le)]
  congr 1
  rw [integral_exp_mul_Ioi (neg_neg_of_pos hk) 0]
  simp

/-- Infinite-horizon interval Green mass is uniformly finite. -/
theorem interval_green_finite_mass
    (hH : HormanderHypoellipticityStatement)
    (hLE : LiebermanEllipsoidDirichletStatement)
    (lam Lam m Lb length : ℝ) (hlam : 0 < lam) (hlength : 0 < length) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (a c : ℝ) (_hac : a < c) (B : CoefficientField 1) (b : Vec 1 → Vec 1),
      SourceSetting lam Lam m Lb (oneDimensionalAxisBox a c) B b →
      ∀ (hJ : MeasurableSet (oneDimensionalAxisBox a c))
      (S : TerminalOperatorFamily (oneDimensionalAxisBox a c) stationary)
      (K : MovingFiberKernel (oneDimensionalAxisBox a c) stationary),
      RealizesTerminalEvolution (oneDimensionalAxisBox a c) stationary hJ
        (zIndependentCoefficient B) b S K →
      c - a = length → ∀ (σ : ℝ)
      (μ : Measure (EvolutionState (oneDimensionalAxisBox a c) stationary σ))
      [IsFiniteMeasure μ] (Γ : Measure (GreenCarrier 1)),
      IsGreenMeasure K σ ⊤ μ Γ → Γ univ ≤ ENNReal.ofReal C * μ univ ∧ Γ univ < ⊤ := by
  obtain ⟨C, k, hC, hk, hmass⟩ :=
    interval_mass_decay hH hLE lam Lam m Lb length hlam hlength
  refine ⟨C * k⁻¹, mul_pos hC (inv_pos.mpr hk), ?_⟩
  intro a c hac B b hs hJ S K hr hlen σ μ _ Γ hΓ
  have hp := (interval_evolution_clauses hH hLE hac B b hs hJ S K hr).2.1
  have hpoint : ∀ (p : EvolutionState (oneDimensionalAxisBox a c) stationary σ)
      (t : ElapsedTime ⊤), K.master (elapsedQuery σ p t) univ ≤
      ENNReal.ofReal (C * exp (-k * t.1)) := by
    intro p t
    have hv : p.1.1 ∈ oneDimensionalAxisBox a c := by
      simpa only [evolutionStateSet, mem_prod, movingDomain_stationary] using p.2.1
    have hm := hmass a c hac B b hs hJ S K hr hlen σ (σ + t.1)
      (le_add_of_nonneg_right t.2.1.le) ⟨p.1.1, hv⟩
    have he := interval_parabolic_mass_eq_master hJ K B hp σ (σ + t.1)
      (le_add_of_nonneg_right t.2.1.le) p.1.1 p.1.2 p.2.1
    unfold Measure.real at hm
    rw [he] at hm
    have hf : K.master (elapsedQuery σ p t) univ ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.one_ne_top (K.mass_le_one _)
    rw [← ENNReal.ofReal_toReal hf]
    apply ENNReal.ofReal_le_ofReal
    simpa only [movingQuery, elapsedQuery, add_sub_cancel_left] using hm
  have hbound : Γ univ ≤ ENNReal.ofReal (C * k⁻¹) * μ univ := by
    rw [← lintegral_one, hΓ _ measurable_const]
    simp
    calc
      _ ≤ ∫⁻ _p, ∫⁻ t : ElapsedTime ⊤,
          ENNReal.ofReal (C * exp (-k * t.1)) ∂elapsedVolume ⊤ ∂μ :=
        lintegral_mono fun p => lintegral_mono fun t => hpoint p t
      _ = _ := by
        simp_rw [ENNReal.ofReal_mul hC.le]
        rw [lintegral_const_mul _ (by fun_prop), lintegral_interval_killing_profile hk,
          lintegral_const]
  exact ⟨hbound, hbound.trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top μ univ))⟩

end HypoellipticAleksandrov.KineticAleksandrov.Interval
