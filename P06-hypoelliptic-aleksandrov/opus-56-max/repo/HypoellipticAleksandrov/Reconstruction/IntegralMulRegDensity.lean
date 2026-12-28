module

public import HypoellipticAleksandrov.Definitions
public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Tactic.Linarith
public import HypoellipticAleksandrov.Maximum.TruncLe
public import HypoellipticAleksandrov.Foundation.ParabolicLinear
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Integral.PeakFunction
public import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Probability.Kernel.Disintegration.StandardBorel
public import Mathlib.Probability.Kernel.MeasurableIntegral
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd

@[expose] public section
noncomputable section

open Set MeasureTheory Filter ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace KineticAleksandrovChallenge

/-- Minkowski's inequality when the left-hand side is finite (duality argument). -/
lemma minkowski_aux {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {m : Measure α} {ν : Measure β} [SFinite m] [SFinite ν] {p : ℝ} (hp : 1 < p) {F : α → β → ℝ≥0∞}
    (hF : Measurable (Function.uncurry F))
    (hA : ∫⁻ y, (∫⁻ ξ, F y ξ ∂ν) ^ p ∂m ≠ ⊤) :
    (∫⁻ y, (∫⁻ ξ, F y ξ ∂ν) ^ p ∂m) ^ (1 / p) ≤
      ∫⁻ ξ, (∫⁻ y, F y ξ ^ p ∂m) ^ (1 / p) ∂ν := by
  set I : α → ℝ≥0∞ := fun y => ∫⁻ ξ, F y ξ ∂ν with hI
  have hIm : Measurable I := hF.lintegral_prod_right'
  set A := ∫⁻ y, I y ^ p ∂m with hAdef
  set B := ∫⁻ ξ, (∫⁻ y, F y ξ ^ p ∂m) ^ (1 / p) ∂ν with hBdef
  have hq := Real.HolderConjugate.conjExponent hp
  set q := p.conjExponent with hqdef
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < q := hq.symm.pos
  have hpq : 1 / p + 1 / q = 1 := by simpa using hq.inv_add_inv_eq_one
  have hq1 : p - 1 = p / q := by
    have := hq.inv_add_inv_eq_one
    field_simp at this ⊢
    linarith
  have hIpow : Measurable fun y => I y ^ (p - 1) := hIm.pow_const _
  have hpq' : (p - 1) * q = p := by rw [hq1]; field_simp
  have hFy : ∀ y, Measurable (F y) := fun y => hF.comp measurable_prodMk_left
  have hFξ : ∀ ξ, Measurable fun y => F y ξ := fun ξ => hF.comp measurable_prodMk_right
  have hNm : Measurable fun ξ => (∫⁻ y, F y ξ ^ p ∂m) ^ (1 / p) := by
    have : Measurable fun z : β × α => F z.2 z.1 ^ p := (hF.comp measurable_swap).pow_const p
    exact (this.lintegral_prod_right').pow_const _
  have key : A ≤ A ^ (1 / q) * B := by
    calc A = ∫⁻ y, I y ^ (p - 1) * I y ∂m := by
          refine lintegral_congr fun y => ?_
          conv_lhs => rw [show p = (p - 1) + 1 by ring]
          rw [ENNReal.rpow_add_of_nonneg _ _ (by linarith) (by linarith), ENNReal.rpow_one]
      _ = ∫⁻ y, ∫⁻ ξ, I y ^ (p - 1) * F y ξ ∂ν ∂m := by
          refine lintegral_congr fun y => ?_
          rw [lintegral_const_mul _ (hFy y)]
      _ = ∫⁻ ξ, ∫⁻ y, I y ^ (p - 1) * F y ξ ∂m ∂ν := by
          refine lintegral_lintegral_swap ?_
          exact ((hIpow.comp measurable_fst).mul hF).aemeasurable
      _ ≤ ∫⁻ ξ, (∫⁻ y, F y ξ ^ p ∂m) ^ (1 / p) * (A ^ (1 / q)) ∂ν := by
          refine lintegral_mono fun ξ => ?_
          have h := ENNReal.lintegral_mul_le_Lp_mul_Lq m hq (hFξ ξ).aemeasurable
            hIpow.aemeasurable
          have h2 : ∫⁻ y, (I y ^ (p - 1)) ^ q ∂m = A := by
            refine lintegral_congr fun y => ?_
            rw [← ENNReal.rpow_mul, hpq']
          simp only [Pi.mul_apply, h2] at h
          calc ∫⁻ y, I y ^ (p - 1) * F y ξ ∂m
              = ∫⁻ y, F y ξ * I y ^ (p - 1) ∂m := lintegral_congr fun y => mul_comm _ _
            _ ≤ _ := h
      _ = A ^ (1 / q) * B := by
          rw [lintegral_mul_const _ hNm, mul_comm]
  by_cases hA0 : A = 0
  · rw [hA0, ENNReal.zero_rpow_of_pos (by positivity)]
    exact zero_le
  · have hq' : 0 < 1 / q := by positivity
    have hsplit : A = A ^ (1 / q) * A ^ (1 / p) := by
      rw [← ENNReal.rpow_add_of_nonneg _ _ hq'.le (by positivity), add_comm, hpq,
        ENNReal.rpow_one]
    have hne0 : A ^ (1 / q) ≠ 0 := (ENNReal.rpow_pos (pos_iff_ne_zero.2 hA0) hA).ne'
    have hneT : A ^ (1 / q) ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hq'.le hA
    rw [← ENNReal.mul_le_mul_iff_right hne0 hneT]
    calc A ^ (1 / q) * A ^ (1 / p) = A := hsplit.symm
      _ ≤ _ := key

/-- The truncation is jointly measurable. -/
lemma measurable_trunc {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {m : Measure α} {ν : Measure β} [SigmaFinite m] [SigmaFinite ν] {F : α → β → ℝ≥0∞} (hF : Measurable (Function.uncurry F)) (n : ℕ) :
    Measurable (Function.uncurry (trunc m ν F n)) := by
  unfold trunc
  exact (hF.min measurable_const).indicator
    ((measurableSet_spanningSets m n).prod (measurableSet_spanningSets ν n))

/-- The truncation is monotone in `n`. -/
lemma trunc_mono {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {m : Measure α} {ν : Measure β} [SigmaFinite m] [SigmaFinite ν] {F : α → β → ℝ≥0∞} (y : α) (ξ : β) : Monotone fun n => trunc m ν F n y ξ := by
  intro a b hab
  show trunc m ν F a y ξ ≤ trunc m ν F b y ξ
  unfold trunc
  by_cases h : (y, ξ) ∈ spanningSets m a ×ˢ spanningSets ν a
  · have h2 : (y, ξ) ∈ spanningSets m b ×ˢ spanningSets ν b :=
      ⟨spanningSets_mono hab h.1, spanningSets_mono hab h.2⟩
    rw [Set.indicator_of_mem h, Set.indicator_of_mem h2]
    exact min_le_min le_rfl (by exact_mod_cast hab)
  · rw [Set.indicator_of_notMem h]; exact zero_le

/-- The truncations increase to `F`. -/
lemma iSup_trunc {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {m : Measure α} {ν : Measure β} [SigmaFinite m] [SigmaFinite ν] {F : α → β → ℝ≥0∞} (y : α) (ξ : β) : ⨆ n, trunc m ν F n y ξ = F y ξ := by
  refine le_antisymm (iSup_le fun n => trunc_le n y ξ) ?_
  refine le_of_forall_lt fun c hc => ?_
  obtain ⟨N, hN⟩ := mem_iUnion.1 (by rw [iUnion_spanningSets]; trivial : y ∈ ⋃ n, spanningSets m n)
  obtain ⟨N', hN'⟩ := mem_iUnion.1 (by rw [iUnion_spanningSets]; trivial :
    ξ ∈ ⋃ n, spanningSets ν n)
  obtain ⟨k, hk⟩ := ENNReal.exists_nat_gt (hc.trans_le le_top).ne
  have hmem : (y, ξ) ∈ spanningSets m (max (max N N') k) ×ˢ spanningSets ν (max (max N N') k) :=
    ⟨spanningSets_mono (le_trans (le_max_left _ _) (le_max_left _ _)) hN,
      spanningSets_mono (le_trans (le_max_right _ _) (le_max_left _ _)) hN'⟩
  refine lt_of_lt_of_le ?_ (le_iSup _ (max (max N N') k))
  unfold trunc
  rw [Set.indicator_of_mem hmem]
  exact lt_min hc (hk.trans_le (by exact_mod_cast le_max_right _ _))

/-- The truncated Minkowski left-hand side is finite. -/
lemma lintegral_trunc_ne_top {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {m : Measure α} {ν : Measure β} [SigmaFinite m] [SigmaFinite ν] {F : α → β → ℝ≥0∞} {p : ℝ} (hp : 0 < p) (n : ℕ) :
    ∫⁻ y, (∫⁻ ξ, trunc m ν F n y ξ ∂ν) ^ p ∂m ≠ ⊤ := by
  set c : ℝ≥0∞ := n * ν (spanningSets ν n) with hc
  have hcT : c ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top n) (measure_spanningSets_lt_top ν n).ne
  have hI : ∀ y, ∫⁻ ξ, trunc m ν F n y ξ ∂ν ≤ (spanningSets m n).indicator (fun _ => c) y := by
    intro y
    by_cases hy : y ∈ spanningSets m n
    · rw [Set.indicator_of_mem hy]
      calc ∫⁻ ξ, trunc m ν F n y ξ ∂ν
          ≤ ∫⁻ ξ, (spanningSets ν n).indicator (fun _ => (n : ℝ≥0∞)) ξ ∂ν := by
            refine lintegral_mono fun ξ => ?_
            unfold trunc
            by_cases hξ : ξ ∈ spanningSets ν n
            · rw [Set.indicator_of_mem (show (y, ξ) ∈ spanningSets m n ×ˢ spanningSets ν n from
                ⟨hy, hξ⟩), Set.indicator_of_mem hξ]
              exact min_le_right _ _
            · rw [Set.indicator_of_notMem (fun h => hξ h.2)]; exact zero_le
        _ = c := by
            rw [lintegral_indicator_const (measurableSet_spanningSets ν n), hc]
    · rw [Set.indicator_of_notMem hy]
      have : ∀ ξ, trunc m ν F n y ξ = 0 := fun ξ => by
        unfold trunc
        exact Set.indicator_of_notMem (fun h => hy h.1) _
      simp [this]
  refine ne_top_of_le_ne_top (b := ∫⁻ y, (spanningSets m n).indicator (fun _ => c ^ p) y ∂m) ?_ ?_
  · rw [lintegral_indicator_const (measurableSet_spanningSets m n)]
    exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hp.le hcT)
      (measure_spanningSets_lt_top m n).ne
  · refine lintegral_mono fun y => ?_
    refine (ENNReal.rpow_le_rpow (hI y) hp.le).trans ?_
    by_cases hy : y ∈ spanningSets m n
    · rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy]
    · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy, ENNReal.zero_rpow_of_pos hp]

/-- Minkowski's integral inequality for nonnegative jointly measurable functions. -/
theorem minkowski_integral {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {m : Measure α} {ν : Measure β} [SigmaFinite m] [SigmaFinite ν] {p : ℝ} (hp : 1 < p)
    {F : α → β → ℝ≥0∞} (hF : Measurable (Function.uncurry F)) :
    (∫⁻ y, (∫⁻ ξ, F y ξ ∂ν) ^ p ∂m) ^ (1 / p) ≤
      ∫⁻ ξ, (∫⁻ y, F y ξ ^ p ∂m) ^ (1 / p) ∂ν := by
  have hp0 : 0 < p := by linarith
  set B := ∫⁻ ξ, (∫⁻ y, F y ξ ^ p ∂m) ^ (1 / p) ∂ν with hB
  have hGm := measurable_trunc (m := m) (ν := ν) hF
  have hn : ∀ n, ∫⁻ y, (∫⁻ ξ, trunc m ν F n y ξ ∂ν) ^ p ∂m ≤ B ^ p := by
    intro n
    have h2 : ∫⁻ ξ, (∫⁻ y, trunc m ν F n y ξ ^ p ∂m) ^ (1 / p) ∂ν ≤ B := lintegral_mono fun ξ => ENNReal.rpow_le_rpow (lintegral_mono fun y => ENNReal.rpow_le_rpow (trunc_le n y ξ) hp0.le) (by positivity)
    have h3 := ENNReal.rpow_le_rpow ((minkowski_aux hp (hGm n) (lintegral_trunc_ne_top hp0 n)).trans h2) hp0.le
    rwa [← ENNReal.rpow_mul, one_div, inv_mul_cancel₀ hp0.ne', ENNReal.rpow_one] at h3
  have hI : ∀ y, ⨆ n, ∫⁻ ξ, trunc m ν F n y ξ ∂ν = ∫⁻ ξ, F y ξ ∂ν := by
    intro y
    have hmeas : ∀ n, Measurable fun ξ => trunc m ν F n y ξ :=
      fun n => (hGm n).comp measurable_prodMk_left
    have := lintegral_iSup (μ := ν) hmeas (fun a b hab ξ => trunc_mono y ξ hab)
    rw [← this]
    exact lintegral_congr (iSup_trunc y)
  have hA : ∫⁻ y, (∫⁻ ξ, F y ξ ∂ν) ^ p ∂m =
      ⨆ n, ∫⁻ y, (∫⁻ ξ, trunc m ν F n y ξ ∂ν) ^ p ∂m := by
    rw [← lintegral_iSup]
    · refine lintegral_congr fun y => ?_
      rw [← hI y]
      exact (ENNReal.monotone_rpow_of_nonneg hp0.le).map_iSup_of_continuousAt
        (ENNReal.continuous_rpow_const.continuousAt) (ENNReal.zero_rpow_of_pos hp0)
    · intro n
      fun_prop
    · intro a b hab y
      exact ENNReal.rpow_le_rpow (lintegral_mono fun ξ => trunc_mono y ξ hab) hp0.le
  have hAB : ∫⁻ y, (∫⁻ ξ, F y ξ ∂ν) ^ p ∂m ≤ B ^ p := by
    simp_all
  have := ENNReal.rpow_le_rpow hAB (show 0 ≤ 1 / p by positivity)
  rwa [← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne', ENNReal.rpow_one] at this

open Complex in
/-- The `L^γ(m)` norm of the fibre height is the Minkowski integral of the `L^γ` norms of the
Fourier representatives, for any measurable `g` and Markov kernel `κ`. -/
lemma eLpNorm_fiberHeight_le {Y : Type*} [MeasurableSpace Y] {d : ℕ} {m : Measure Y} [SigmaFinite m] {g : Y → ℝ≥0∞}
    (hg : Measurable g) (κ : Kernel Y (Vec d)) [IsMarkovKernel κ] {γ : ℝ} (hγ : 1 < γ) :
    eLpNorm (fiberHeight g κ) (ENNReal.ofReal γ) m ≤
      ENNReal.ofReal (((2 * Real.pi) ^ d)⁻¹) *
        ∫⁻ ξ, eLpNorm (fiberDensity g κ ξ) (ENNReal.ofReal γ) m := by
  have hγ0 : 0 < γ := by linarith
  have hp0 : ENNReal.ofReal γ ≠ 0 := by simpa using hγ0
  have hpT : ENNReal.ofReal γ ≠ ⊤ := ENNReal.ofReal_ne_top
  set c : ℝ≥0∞ := ENNReal.ofReal (((2 * Real.pi) ^ d)⁻¹) with hc
  set F : Y → Vec d → ℝ≥0∞ := fun y ξ => ‖fiberDensity g κ ξ y‖ₑ with hF
  have hFm : Measurable (Function.uncurry F) :=
    ((measurable_fiberDensity hg κ).comp measurable_swap).enorm
  have hmink := minkowski_integral (m := m) (ν := (volume : Measure (Vec d))) hγ hFm
  have hHm := measurable_fiberHeight hg κ
  have hnorm : ∀ ξ, eLpNorm (fiberDensity g κ ξ) (ENNReal.ofReal γ) m =
      (∫⁻ y, F y ξ ^ γ ∂m) ^ (1 / γ) := by
    intro ξ
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hpT
      (measurable_fiberDensity_right hg κ ξ).aestronglyMeasurable, ENNReal.toReal_ofReal hγ0.le]
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hpT hHm.aestronglyMeasurable,
    ENNReal.toReal_ofReal hγ0.le]
  simp_rw [hnorm]
  have h1 : ∫⁻ y, ‖fiberHeight g κ y‖ₑ ^ γ ∂m =
      c ^ γ * ∫⁻ y, (∫⁻ ξ, F y ξ) ^ γ ∂m := by
    rw [← lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hγ0.le
      ENNReal.ofReal_ne_top)]
    refine lintegral_congr fun y => ?_
    rw [enorm_eq_self, fiberHeight, ENNReal.mul_rpow_of_nonneg _ _ hγ0.le]
  rw [h1, ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
    mul_one_div_cancel hγ0.ne', ENNReal.rpow_one]
  exact mul_le_mul_right hmink c

open Complex in
/-- A function in `L^γ` with `γ > 0` is finite almost everywhere. -/
lemma ae_lt_top_of_eLpNorm_lt_top {Y : Type*} [MeasurableSpace Y] {m : Measure Y} {H : Y → ℝ≥0∞} (hH : Measurable H) {γ : ℝ}
    (hγ : 0 < γ) (h : eLpNorm H (ENNReal.ofReal γ) m < ⊤) : ∀ᵐ y ∂m, H y < ⊤ := by
  have hp0 : ENNReal.ofReal γ ≠ 0 := by simpa using hγ
  rw [eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top hp0 ENNReal.ofReal_ne_top
    hH.aestronglyMeasurable, ENNReal.toReal_ofReal hγ.le] at h
  have h2 := ae_lt_top (hH.enorm.pow_const γ) h.ne
  filter_upwards [h2] with y hy
  rw [enorm_eq_self] at hy
  by_contra hcon
  rw [not_lt, top_le_iff] at hcon
  rw [hcon, ENNReal.top_rpow_of_pos hγ] at hy
  exact lt_irrefl _ hy

open Complex in
/-- **Step Lemma 5.2.**  Under the hypotheses of
`fiber_disintegration`, Minkowski's integral inequality gives
`‖H‖_{L^γ(m)} ≤ 𝖧 = (2π)^{-d} ∫ ‖k ξ‖_{L^γ(m)} dξ`. If `𝖧 < ∞` then `H(y) < ∞` and
`ξ ↦ k̃^ξ(y)` is integrable for `m`-almost every `y`. -/
theorem fiber_height_minkowski {Y : Type*} [MeasurableSpace Y] {d : ℕ} {m : Measure Y} [SigmaFinite m] (Γ : Measure (Y × Vec d))
    [IsFiniteMeasure Γ] {g : Y → ℝ≥0∞} (hg : Measurable g) (hΓ : Γ.fst = m.withDensity g)
    (k : Vec d → Y → ℂ)
    (hk : ∀ ξ, Integrable (k ξ) m ∧ ∀ E, MeasurableSet E →
      ∫ y in E, k ξ y ∂m = ∫ p in E ×ˢ univ,
        cexp (-((vecDot ξ p.2) * I)) ∂Γ)
    {γ : ℝ} (hγ : 1 < γ) :
    eLpNorm (fiberHeight g Γ.condKernel) (ENNReal.ofReal γ) m ≤
        ENNReal.ofReal (((2 * Real.pi) ^ d)⁻¹) *
          ∫⁻ ξ, eLpNorm (k ξ) (ENNReal.ofReal γ) m ∧
      (ENNReal.ofReal (((2 * Real.pi) ^ d)⁻¹) *
          ∫⁻ ξ, eLpNorm (k ξ) (ENNReal.ofReal γ) m < ⊤ →
        ∀ᵐ y ∂m, fiberHeight g Γ.condKernel y < ⊤ ∧
          Integrable (fun ξ => fiberDensity g Γ.condKernel ξ y)) := by
  obtain ⟨-, -, -, -, -, -, hnorm, hHm⟩ := fiber_disintegration Γ hg hΓ k hk
  have hle := eLpNorm_fiberHeight_le (m := m) hg Γ.condKernel hγ
  rw [hnorm (ENNReal.ofReal γ)] at hle
  refine ⟨hle, fun hfin => ?_⟩
  filter_upwards [ae_lt_top_of_eLpNorm_lt_top hHm (by linarith) (lt_of_le_of_lt hle hfin)] with y hy
  refine ⟨hy, ⟨(continuous_const.mul (continuous_fiberFourier _ y)).aestronglyMeasurable, ?_⟩⟩
  have hc : ENNReal.ofReal (((2 * Real.pi) ^ d)⁻¹) ≠ 0 := by
    positivity
  have : ∫⁻ ξ, ‖fiberDensity g Γ.condKernel ξ y‖ₑ < ⊤ := by
    rcases ENNReal.mul_lt_top_iff.1 hy with ⟨_, h⟩ | h | h
    · gcongr
    · grind
    · rw [h]; exact ENNReal.zero_lt_top
  exact this

open Complex in
/-- The Fourier transform `ξ ↦ ∫ e^{-i ξ·x} dμ(x)` of a measure on `ℝ^d`. -/
def vecFourier {d : ℕ} (μ : Measure (Vec d)) (ξ : Vec d) : ℂ :=
  ∫ x, cexp (-((vecDot ξ x) * I)) ∂μ

open Complex in
/-- The inversion density `(2π)^{-d} Re ∫ e^{i ξ·z} μ̂(ξ) dξ` of a measure on `ℝ^d`. -/
def vecInvDensity {d : ℕ} (μ : Measure (Vec d)) (z : Vec d) : ℝ :=
  ((2 * Real.pi) ^ d)⁻¹ * (vecInvIntegral (vecFourier μ) z).re

open Complex in
open Module in
/-- Fourier transform of a finite measure with the convention `e^{-i⟨ξ,x⟩}`. -/
noncomputable def measureFourier {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MeasurableSpace V] (μ : Measure V) (ξ : V) : ℂ :=
  ∫ x, cexp (-((⟪ξ, x⟫) * I)) ∂μ

open Complex in
open Module in
/-- The Fourier-inversion integral `∫ e^{i⟨ξ,z⟩} φ(ξ) dξ`. -/
noncomputable def invIntegral {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] (φ : V → ℂ) (z : V) : ℂ :=
  ∫ ξ, cexp (I * (⟪ξ, z⟫)) * φ ξ

open Complex in
open Module in
/-- The candidate density `(2π)^{-d} Re ∫ e^{i⟨ξ,z⟩} φ(ξ) dξ`. -/
noncomputable def invDensity {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] (μ : Measure V) (z : V) : ℝ :=
  ((2 * Real.pi) ^ finrank ℝ V)⁻¹ * (invIntegral (measureFourier μ) z).re

open Complex in
open Module in
/-- Gaussian peak kernel `c^d π^{d/2} e^{-π² c² ‖u‖²}`. -/
noncomputable def gaussPeak (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (c : ℝ) (u : V) : ℝ :=
  c ^ finrank ℝ V * peakProfile V (c • u)

open Complex in
open Module in
/-- The Gaussian-regularised density `μ * (Gaussian)`. -/
noncomputable def regDensity {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MeasurableSpace V] (μ : Measure V) (c : ℝ) (z : V) : ℝ :=
  ∫ x, gaussPeak V c (z - x) ∂μ

open Complex in
open Module in
/-- Damping parameter. -/
noncomputable def dampingParam (c : ℝ) : ℝ := (4 * Real.pi ^ 2 * c ^ 2)⁻¹

open Complex in
open Module in
/-- The damping parameter is positive for `c > 0`. -/
lemma dampingParam_pos {c : ℝ} (hc : 0 < c) : 0 < dampingParam c := by
  have := Real.pi_pos
  unfold dampingParam
  positivity

open Complex in
open Module in
/-- Normalising constants: `(2π)^{-n} (π / b_c)^{n/2} = c^n π^{n/2}`. -/
lemma peak_const (n : ℕ) {c : ℝ} (hc : 0 < c) :
    ((2 * Real.pi) ^ n)⁻¹ * (Real.pi / dampingParam c) ^ (n / 2 : ℝ) =
      c ^ n * Real.pi ^ (n / 2 : ℝ) := by
  have hpi := Real.pi_pos
  have h1 : Real.pi / dampingParam c = (2 * Real.pi * c) ^ 2 * Real.pi := by
    unfold dampingParam
    field_simp
    norm_num
  have h2 : ((2 * Real.pi * c) ^ 2 * Real.pi) ^ (n / 2 : ℝ) =
      (2 * Real.pi * c) ^ n * Real.pi ^ (n / 2 : ℝ) := by
    rw [Real.mul_rpow (by positivity) hpi.le, ← Real.rpow_natCast (2 * Real.pi * c) 2,
      ← Real.rpow_mul (by positivity), ← Real.rpow_natCast (2 * Real.pi * c) n]
    congr 2
    push_cast
    ring
  rw [h1, h2]
  have : (2 * Real.pi) ^ n ≠ 0 := by positivity
  field_simp
  ring

open Complex in
open Module in
/-- The Fourier transform of the damping Gaussian is the Gaussian peak kernel. -/
lemma gaussian_inner_integral {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {c : ℝ} (hc : 0 < c) (w : V) :
    ∫ ξ : V, cexp (-((dampingParam c : ℝ) : ℂ) * (‖ξ‖ : ℂ) ^ 2 + I * ((⟪w, ξ⟫ : ℝ) : ℂ)) =
      (((2 * Real.pi) ^ finrank ℝ V * gaussPeak V c w : ℝ) : ℂ) := by
  have hpi := Real.pi_pos
  have hb : 0 < (((dampingParam c : ℝ) : ℂ)).re := by
    rw [Complex.ofReal_re]; exact dampingParam_pos hc
  rw [GaussianFourier.integral_cexp_neg_mul_sq_norm_add hb I w]
  have h1 : ((Real.pi : ℂ) / ((dampingParam c : ℝ) : ℂ)) ^ ((finrank ℝ V : ℂ) / 2) =
      (((Real.pi / dampingParam c) ^ ((finrank ℝ V : ℝ) / 2) : ℝ) : ℂ) := by
    rw [Complex.ofReal_cpow (div_nonneg hpi.le (dampingParam_pos hc).le)]
    push_cast
    rfl
  have h2 : I ^ 2 * (‖w‖ : ℂ) ^ 2 / (4 * ((dampingParam c : ℝ) : ℂ)) =
      ((-Real.pi ^ 2 * ‖c • w‖ ^ 2 : ℝ) : ℂ) := by
    have : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
    have : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast hpi.ne'
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc]
    unfold dampingParam
    push_cast
    field_simp
    simp
  rw [h1, h2, ← Complex.ofReal_exp, ← Complex.ofReal_mul]
  congr 1
  unfold gaussPeak peakProfile
  have hk := peak_const (finrank ℝ V) hc
  have hA : (Real.pi / dampingParam c) ^ ((finrank ℝ V : ℝ) / 2) =
      (2 * Real.pi) ^ finrank ℝ V * (c ^ finrank ℝ V * Real.pi ^ ((finrank ℝ V : ℝ) / 2)) := by
    rw [← hk, mul_inv_cancel_left₀ (by positivity)]
  rw [hA]
  ring

open Complex in
open Module in
/-- Fubini: the Gaussian-damped inversion integral is `(2π)^d` times the Gaussian
regularisation `∫ gaussPeak c (z - x) dμ(x)` of `μ`. -/
lemma regularized_eq {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] (μ : Measure V) [IsFiniteMeasure μ] {c : ℝ} (hc : 0 < c) (z : V) :
    ∫ ξ : V, cexp (-((dampingParam c : ℝ) : ℂ) * (‖ξ‖ : ℂ) ^ 2) *
        (cexp (I * ((⟪ξ, z⟫ : ℝ) : ℂ)) * measureFourier μ ξ) =
      ((2 * Real.pi) ^ finrank ℝ V : ℝ) * ∫ x, ((gaussPeak V c (z - x) : ℝ) : ℂ) ∂μ := by
  set b : ℂ := ((dampingParam c : ℝ) : ℂ) with hb
  have step_a : ∀ ξ : V, cexp (-b * (‖ξ‖ : ℂ) ^ 2) *
        (cexp (I * ((⟪ξ, z⟫ : ℝ) : ℂ)) * measureFourier μ ξ) =
      ∫ x, cexp (-b * (‖ξ‖ : ℂ) ^ 2 + I * ((⟪z - x, ξ⟫ : ℝ) : ℂ)) ∂μ := by
    intro ξ
    unfold measureFourier
    rw [← integral_const_mul, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only
    rw [← Complex.exp_add, ← Complex.exp_add, inner_sub_left, real_inner_comm ξ z,
      real_inner_comm ξ x]
    congr 1
    push_cast
    ring
  simp_rw [step_a]
  have hb0 : 0 < b.re := by rw [hb, Complex.ofReal_re]; exact dampingParam_pos hc
  have hG : Integrable (fun ξ : V => ‖cexp (-b * (‖ξ‖ : ℂ) ^ 2 + 0 * ((⟪(0 : V), ξ⟫ : ℝ) : ℂ))‖) :=
    (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add hb0 0 0).norm
  have hint : Integrable (Function.uncurry fun (ξ : V) (x : V) =>
      cexp (-b * (‖ξ‖ : ℂ) ^ 2 + I * ((⟪z - x, ξ⟫ : ℝ) : ℂ))) (volume.prod μ) := by
    have h2 : Integrable (fun p : V × V =>
        ‖cexp (-b * (‖p.1‖ : ℂ) ^ 2 + 0 * ((⟪(0 : V), p.1⟫ : ℝ) : ℂ))‖ * (1 : ℝ))
        (volume.prod μ) := hG.mul_prod (integrable_const (1 : ℝ))
    refine h2.mono' ?_ (Filter.Eventually.of_forall fun p => ?_)
    · exact (by fun_prop : Continuous fun p : V × V => cexp (-b * (‖p.1‖ : ℂ) ^ 2 +
          I * ((⟪z - p.2, p.1⟫ : ℝ) : ℂ))).aestronglyMeasurable
    · show ‖cexp (-b * (‖p.1‖ : ℂ) ^ 2 + I * ((⟪z - p.2, p.1⟫ : ℝ) : ℂ))‖ ≤
        ‖cexp (-b * (‖p.1‖ : ℂ) ^ 2 + 0 * ((⟪(0 : V), p.1⟫ : ℝ) : ℂ))‖ * 1
      rw [Complex.norm_exp, Complex.norm_exp, mul_one]
      apply le_of_eq
      congr 1
      simp [hb, sq]
  rw [integral_integral_swap hint, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only
  rw [hb, gaussian_inner_integral hc (z - x), Complex.ofReal_mul]

open Complex in
open Module in
/-- The regularised density is the real part of the damped inversion integral. -/
lemma two_pi_pow_mul_regDensity {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] (μ : Measure V) [IsFiniteMeasure μ] {c : ℝ} (hc : 0 < c) (z : V) :
    ((2 * Real.pi) ^ finrank ℝ V : ℝ) * regDensity μ c z =
      (∫ ξ : V, cexp (-((dampingParam c : ℝ) : ℂ) * (‖ξ‖ : ℂ) ^ 2) *
        (cexp (I * ((⟪ξ, z⟫ : ℝ) : ℂ)) * measureFourier μ ξ)).re := by
  rw [regularized_eq μ hc z, integral_complex_ofReal, ← Complex.ofReal_mul, Complex.ofReal_re]
  rfl

open Complex in
open Module in
/-- The Gaussian damping factor has modulus at most one. -/
lemma norm_damp_le_one {V : Type*} [NormedAddCommGroup V] {c : ℝ} (hc : 0 < c) (ξ : V) :
    ‖cexp (-((dampingParam c : ℝ) : ℂ) * (‖ξ‖ : ℂ) ^ 2)‖ ≤ 1 := by
  rw [Complex.norm_exp]
  have := dampingParam_pos hc
  simp only [Real.exp_le_one_iff]
  simp [← Complex.ofReal_pow]
  positivity

open Complex in
open Module in
/-- Pointwise domination of the damped inversion integrand. -/
lemma norm_regularized_integrand_le {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MeasurableSpace V] (μ : Measure V) {c : ℝ} (hc : 0 < c) (z ξ : V) :
    ‖cexp (-((dampingParam c : ℝ) : ℂ) * (‖ξ‖ : ℂ) ^ 2) *
        (cexp (I * ((⟪ξ, z⟫ : ℝ) : ℂ)) * measureFourier μ ξ)‖ ≤ ‖measureFourier μ ξ‖ := by
  rw [norm_mul, norm_mul, Complex.norm_exp (I * _)]
  simp only [Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, mul_zero, Real.exp_zero, one_mul, sub_self]
  nlinarith [norm_damp_le_one (V := V) hc ξ, norm_nonneg (measureFourier μ ξ)]

open Complex in
open Module in
/-- Uniform bound `(2π)^{-d} ‖μ̂‖₁` for the regularised density. -/
lemma regDensity_le {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] (μ : Measure V) [IsFiniteMeasure μ] (hφ : Integrable (measureFourier μ))
    {c : ℝ} (hc : 0 < c) (z : V) :
    regDensity μ c z ≤ ((2 * Real.pi) ^ finrank ℝ V)⁻¹ * ∫ ξ, ‖measureFourier μ ξ‖ := by
  have hpos : 0 < (2 * Real.pi) ^ finrank ℝ V := by have := Real.pi_pos; positivity
  have h1 := two_pi_pow_mul_regDensity μ hc z
  have h2 : (∫ ξ : V, cexp (-((dampingParam c : ℝ) : ℂ) * (‖ξ‖ : ℂ) ^ 2) *
        (cexp (I * ((⟪ξ, z⟫ : ℝ) : ℂ)) * measureFourier μ ξ)).re ≤ ∫ ξ, ‖measureFourier μ ξ‖ :=
    (Complex.re_le_norm _).trans
      (norm_integral_le_of_norm_le hφ.norm
        (Filter.Eventually.of_forall fun ξ => norm_regularized_integrand_le μ hc z ξ))
  rw [← h1] at h2
  rw [inv_mul_eq_div, le_div_iff₀ hpos]
  linarith

open Complex in
open Module in
/-- The damping parameter tends to zero as `c → ∞`. -/
lemma tendsto_dampingParam : Tendsto dampingParam atTop (𝓝 0) := by
  have h : Tendsto (fun c : ℝ => 4 * Real.pi ^ 2 * c ^ 2) atTop atTop := by
    have := Real.pi_pos
    exact Tendsto.const_mul_atTop (by positivity) (tendsto_pow_atTop two_ne_zero)
  exact tendsto_inv_atTop_zero.comp h

open Complex in
open Module in
/-- The damped inversion integral converges to the inversion integral (dominated
convergence). -/
lemma tendsto_regularized {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] (μ : Measure V) (hφ : Integrable (measureFourier μ)) (z : V) :
    Tendsto (fun c : ℝ => ∫ ξ : V, cexp (-((dampingParam c : ℝ) : ℂ) * (‖ξ‖ : ℂ) ^ 2) *
        (cexp (I * ((⟪ξ, z⟫ : ℝ) : ℂ)) * measureFourier μ ξ)) atTop
      (𝓝 (invIntegral (measureFourier μ) z)) := by
  refine tendsto_integral_filter_of_dominated_convergence (fun ξ => ‖measureFourier μ ξ‖)
    ?_ ?_ hφ.norm ?_
  · refine Filter.Eventually.of_forall fun c => ?_
    exact (Continuous.aestronglyMeasurable (by fun_prop)).mul
      ((Continuous.aestronglyMeasurable (by fun_prop)).mul hφ.1)
  · filter_upwards [Ioi_mem_atTop (0 : ℝ)] with c hc
    refine Filter.Eventually.of_forall fun ξ => ?_
    rw [norm_mul, norm_mul, Complex.norm_exp (I * _)]
    simp only [Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, mul_zero, Real.exp_zero, one_mul, sub_self]
    nlinarith [norm_damp_le_one (V := V) hc ξ, norm_nonneg (measureFourier μ ξ)]
  · refine Filter.Eventually.of_forall fun ξ => ?_
    have h1 : Tendsto (fun c : ℝ => cexp (-((dampingParam c : ℝ) : ℂ) * (‖ξ‖ : ℂ) ^ 2)) atTop
        (𝓝 1) := by
      have : Tendsto (fun c : ℝ => -((dampingParam c : ℝ) : ℂ) * (‖ξ‖ : ℂ) ^ 2) atTop
          (𝓝 (-((0 : ℝ) : ℂ) * (‖ξ‖ : ℂ) ^ 2)) :=
        ((Complex.continuous_ofReal.tendsto _).comp tendsto_dampingParam).neg.mul_const _
      simpa using this.cexp
    simpa [invIntegral] using h1.mul_const _

open Complex in
open Module in
/-- The regularised density converges pointwise to the inversion density. -/
lemma tendsto_regDensity {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] (μ : Measure V) [IsFiniteMeasure μ] (hφ : Integrable (measureFourier μ))
    (z : V) : Tendsto (fun c : ℝ => regDensity μ c z) atTop (𝓝 (invDensity μ z)) := by
  have h := ((Complex.continuous_re.tendsto _).comp (tendsto_regularized μ hφ z)).const_mul
    (((2 * Real.pi) ^ finrank ℝ V)⁻¹)
  refine h.congr' ?_
  filter_upwards [Ioi_mem_atTop (0 : ℝ)] with c hc
  have hpos : 0 < (2 * Real.pi) ^ finrank ℝ V := by have := Real.pi_pos; positivity
  simp only [Function.comp_apply]
  rw [← two_pi_pow_mul_regDensity μ hc z, inv_mul_cancel_left₀ hpos.ne']

open Complex in
open Module in
/-- The inversion density is bounded by `(2π)^{-d} ‖μ̂‖₁`. -/
lemma invDensity_le {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] (μ : Measure V) [IsFiniteMeasure μ] (hφ : Integrable (measureFourier μ))
    (z : V) : invDensity μ z ≤ ((2 * Real.pi) ^ finrank ℝ V)⁻¹ * ∫ ξ, ‖measureFourier μ ξ‖ :=
  le_of_tendsto (tendsto_regDensity μ hφ z)
    (by filter_upwards [Ioi_mem_atTop (0 : ℝ)] with c hc using regDensity_le μ hφ hc z)

open Complex in
/-- The coordinate equivalence `ℝ^d ≃ EuclideanSpace ℝ (Fin d)`. -/
abbrev toEuclid (d : ℕ) : Vec d ≃ᵐ EuclideanSpace ℝ (Fin d) :=
  MeasurableEquiv.toLp 2 (Vec d)

open Complex in
/-- The Euclidean inner product of coordinate vectors is `vecDot`. -/
lemma inner_toLp {d : ℕ} (ξ x : Vec d) :
    inner ℝ (WithLp.toLp 2 ξ : EuclideanSpace ℝ (Fin d)) (WithLp.toLp 2 x) = vecDot ξ x := by
  simp only [PiLp.inner_apply, vecDot, RCLike.inner_apply, conj_trivial]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

open Complex in
/-- The Fourier transform on `ℝ^d` agrees with that of the pushforward to Euclidean space. -/
lemma vecFourier_eq {d : ℕ} (μ : Measure (Vec d)) (ξ : Vec d) :
    measureFourier (μ.map (toEuclid d)) (WithLp.toLp 2 ξ) = vecFourier μ ξ := by
  unfold measureFourier vecFourier
  rw [(toEuclid d).measurableEmbedding.integral_map]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [toEuclid, MeasurableEquiv.toLp_apply, inner_toLp]

open Complex in
/-- The inversion integral agrees with that of the pushforward to Euclidean space. -/
lemma invIntegral_eq {d : ℕ} (μ : Measure (Vec d)) (z : Vec d) :
    invIntegral (measureFourier (μ.map (toEuclid d))) (WithLp.toLp 2 z) =
      vecInvIntegral (vecFourier μ) z := by
  unfold invIntegral vecInvIntegral
  rw [← (PiLp.volume_preserving_toLp (Fin d)).integral_comp
    (toEuclid d).measurableEmbedding]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
  simp only [inner_toLp, vecFourier_eq]

open Complex in
/-- The inversion density agrees with that of the pushforward to Euclidean space. -/
lemma invDensity_eq {d : ℕ} (μ : Measure (Vec d)) (z : Vec d) :
    invDensity (μ.map (toEuclid d)) (WithLp.toLp 2 z) = vecInvDensity μ z := by
  unfold invDensity vecInvDensity
  rw [invIntegral_eq, finrank_euclideanSpace_fin]

open Complex in
/-- Integrability of the Fourier transform is preserved by the coordinate equivalence. -/
lemma integrable_vecFourier_iff {d : ℕ} (μ : Measure (Vec d)) :
    Integrable (measureFourier (μ.map (toEuclid d))) ↔ Integrable (vecFourier μ) := by
  rw [← (PiLp.volume_preserving_toLp (Fin d)).integrable_comp_emb
    (toEuclid d).measurableEmbedding]
  refine integrable_congr (Filter.Eventually.of_forall fun ξ => ?_)
  exact vecFourier_eq μ ξ

open Complex in
/-- The `L^1` norm of the Fourier transform is preserved by the coordinate equivalence. -/
lemma integral_norm_vecFourier {d : ℕ} (μ : Measure (Vec d)) :
    ∫ ξ, ‖measureFourier (μ.map (toEuclid d)) ξ‖ = ∫ ξ, ‖vecFourier μ ξ‖ := by
  rw [← (PiLp.volume_preserving_toLp (Fin d)).integral_comp (toEuclid d).measurableEmbedding]
  exact integral_congr_ae (Filter.Eventually.of_forall fun ξ => by
    simp only [vecFourier_eq])

open Complex in
/-- The inversion density is bounded by `(2π)^{-d} ‖μ̂‖₁`. -/
theorem vecInvDensity_le {d : ℕ} (μ : Measure (Vec d)) [IsFiniteMeasure μ] (hφ : Integrable (vecFourier μ)) (z : Vec d) :
    vecInvDensity μ z ≤ ((2 * Real.pi) ^ d)⁻¹ * ∫ ξ, ‖vecFourier μ ξ‖ := by
  have h := invDensity_le (μ.map (toEuclid d)) ((integrable_vecFourier_iff μ).2 hφ)
    (WithLp.toLp 2 z)
  rwa [invDensity_eq, integral_norm_vecFourier, finrank_euclideanSpace_fin] at h

open Complex in
open Module in
/-- The Gaussian peak kernel is nonnegative. -/
lemma gaussPeak_nonneg {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {c : ℝ} (hc : 0 ≤ c) (u : V) : 0 ≤ gaussPeak V c u := by
  unfold gaussPeak peakProfile
  positivity

open Complex in
open Module in
/-- The regularised density is nonnegative. -/
lemma regDensity_nonneg {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MeasurableSpace V] (μ : Measure V) {c : ℝ} (hc : 0 ≤ c) (z : V) : 0 ≤ regDensity μ c z :=
  integral_nonneg fun _ => gaussPeak_nonneg hc _

open Complex in
open Module in
/-- The inversion density is nonnegative. -/
lemma invDensity_nonneg {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] (μ : Measure V) [IsFiniteMeasure μ] (hφ : Integrable (measureFourier μ))
    (z : V) : 0 ≤ invDensity μ z :=
  ge_of_tendsto (tendsto_regDensity μ hφ z)
    (by filter_upwards [Ioi_mem_atTop (0 : ℝ)] with c hc using regDensity_nonneg μ hc.le z)

open Complex in
open Module in
/-- The inversion integral is continuous. -/
lemma continuous_invIntegral {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] (μ : Measure V) (hφ : Integrable (measureFourier μ)) :
    Continuous (invIntegral (measureFourier μ)) := by
  unfold invIntegral
  refine continuous_of_dominated (bound := fun ξ => ‖measureFourier μ ξ‖) (fun z => ?_)
    (fun z => Filter.Eventually.of_forall fun ξ => ?_) hφ.norm
    (Filter.Eventually.of_forall fun ξ => ?_)
  · exact (Continuous.aestronglyMeasurable (by fun_prop)).mul hφ.1
  · rw [norm_mul, Complex.norm_exp]
    simp
  · fun_prop

open Complex in
open Module in
/-- The inversion density is continuous. -/
lemma continuous_invDensity {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] (μ : Measure V) (hφ : Integrable (measureFourier μ)) :
    Continuous (invDensity μ) := by
  unfold invDensity
  exact continuous_const.mul (Complex.continuous_re.comp (continuous_invIntegral μ hφ))

open Complex in
open Module in
/-- The Gaussian peak kernel is continuous. -/
lemma continuous_gaussPeak {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (c : ℝ) : Continuous (gaussPeak V c) := by
  unfold gaussPeak peakProfile
  fun_prop

open Complex in
open Module in
/-- The Gaussian profile has integral one. -/
lemma integral_peakProfile {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] : ∫ w : V, peakProfile V w = 1 := by
  have hpi := Real.pi_pos
  unfold peakProfile
  rw [integral_const_mul, GaussianFourier.integral_rexp_neg_mul_sq_norm (by positivity)]
  nth_rewrite 2 [← pow_one Real.pi]
  rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_sub hpi, ← Real.rpow_mul hpi.le,
    ← Real.rpow_add hpi]
  ring_nf
  exact Real.rpow_zero _

open Complex in
open Module in
/-- The shifted Gaussian peak kernel has integral one. -/
lemma integral_gaussPeak_sub {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {c : ℝ} (hc : 0 < c) (x : V) :
    ∫ z : V, gaussPeak V c (z - x) = 1 := by
  unfold gaussPeak
  rw [integral_sub_right_eq_self (fun z : V => c ^ finrank ℝ V * peakProfile V (c • z)) x,
    integral_const_mul,
    Measure.integral_comp_smul (volume : Measure V) (fun z : V => peakProfile V z) c,
    integral_peakProfile, smul_eq_mul, mul_one, abs_of_pos (by positivity), mul_inv_cancel₀]
  positivity

open Complex in
open Module in
/-- The Gaussian profile is nonnegative. -/
lemma peakProfile_nonneg {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (w : V) : 0 ≤ peakProfile V w := by
  unfold peakProfile; positivity

open Complex in
open Module in
/-- The Gaussian profile decays faster than any power at infinity. -/
lemma tendsto_norm_pow_mul_peakProfile {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] :
    Tendsto (fun w : V => ‖w‖ ^ finrank ℝ V * peakProfile V w) (Bornology.cobounded V) (𝓝 0) := by
  have hpi := Real.pi_pos
  have A : Tendsto (fun (w : V) ↦ Real.pi ^ 2 * ‖w‖ ^ 2) (Bornology.cobounded V) atTop := by
    rw [tendsto_const_mul_atTop_of_pos (by positivity)]
    apply (tendsto_pow_atTop two_ne_zero).comp tendsto_norm_cobounded_atTop
  have B := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (finrank ℝ V / 2) 1
    zero_lt_one |>.comp A |>.const_mul (Real.pi ^ (-finrank ℝ V / 2 : ℝ))
  rw [mul_zero] at B
  convert! B using 2 with x
  simp only [neg_mul, one_mul, Function.comp_apply, ← mul_assoc, ← Real.rpow_natCast, peakProfile]
  congr 1
  rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul Real.pi_pos.le,
    ← Real.rpow_mul (norm_nonneg _), ← mul_assoc, ← Real.rpow_add Real.pi_pos, mul_comm]
  congr <;> ring

open Complex in
open Module in
/-- Approximate identity: Gaussian peaks converge on bounded continuous integrable functions. -/
lemma tendsto_peak_conv {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {ψ : V → ℝ} (hψ : Integrable ψ) (hψc : Continuous ψ) (x : V) :
    Tendsto (fun c : ℝ => ∫ z : V, gaussPeak V c (z - x) * ψ z) atTop (𝓝 (ψ x)) := by
  have := tendsto_integral_comp_smul_smul_of_integrable' (μ := (volume : Measure V))
    (φ := peakProfile V) peakProfile_nonneg integral_peakProfile
    tendsto_norm_pow_mul_peakProfile hψ hψc.continuousAt (x₀ := x)
  refine this.congr fun c => ?_
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  simp only [smul_eq_mul, gaussPeak]
  have h : ‖c • (x - z)‖ = ‖c • (z - x)‖ := by rw [norm_smul, norm_smul, norm_sub_rev]
  simp only [peakProfile, h]

open Complex in
open Module in
/-- The Gaussian peak kernel is bounded by its value at the origin. -/
lemma gaussPeak_le {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {c : ℝ} (hc : 0 ≤ c) (u : V) :
    gaussPeak V c u ≤ c ^ finrank ℝ V * Real.pi ^ (finrank ℝ V / 2 : ℝ) := by
  unfold gaussPeak peakProfile
  have hpi := Real.pi_pos
  have h : Real.exp (-Real.pi ^ 2 * ‖c • u‖ ^ 2) ≤ 1 := by
    rw [Real.exp_le_one_iff]; nlinarith [sq_nonneg ‖c • u‖, sq_nonneg Real.pi]
  have h0 : 0 ≤ Real.pi ^ (finrank ℝ V / 2 : ℝ) := by positivity
  calc c ^ finrank ℝ V * (Real.pi ^ (finrank ℝ V / 2 : ℝ) * Real.exp (-Real.pi ^ 2 * ‖c • u‖ ^ 2))
      ≤ c ^ finrank ℝ V * (Real.pi ^ (finrank ℝ V / 2 : ℝ) * 1) := by gcongr
    _ = _ := by ring

open Complex in
open Module in
/-- The regularised density is continuous. -/
lemma continuous_regDensity {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MeasurableSpace V] [BorelSpace V] (μ : Measure V) [IsFiniteMeasure μ] {c : ℝ} (hc : 0 ≤ c) :
    Continuous (regDensity μ c) := by
  unfold regDensity
  refine continuous_of_dominated
    (bound := fun _ => c ^ finrank ℝ V * Real.pi ^ (finrank ℝ V / 2 : ℝ))
    (fun z => ?_) (fun z => Filter.Eventually.of_forall fun x => ?_) (integrable_const _)
    (Filter.Eventually.of_forall fun x => ?_)
  · exact ((continuous_gaussPeak c).comp
      (continuous_const.sub continuous_id)).aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_of_nonneg (gaussPeak_nonneg hc _)]
    exact gaussPeak_le hc _
  · exact (continuous_gaussPeak c).comp (continuous_id.sub continuous_const)

open Complex in
open Module in
/-- Fubini: pairing a test function with the regularised density. -/
lemma integral_mul_regDensity {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] (μ : Measure V) [IsFiniteMeasure μ] {c : ℝ} (hc : 0 < c)
    {ψ : V → ℝ} (hψ : Continuous ψ) (hψs : HasCompactSupport ψ) :
    ∫ z, ψ z * regDensity μ c z = ∫ x, (∫ z, gaussPeak V c (z - x) * ψ z) ∂μ := by
  have hK := continuous_gaussPeak (V := V) c
  have hnorm : ∀ z, ∫ x, ‖ψ z * gaussPeak V c (z - x)‖ ∂μ = ‖ψ z‖ * regDensity μ c z := by
    intro z
    unfold regDensity
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only
    rw [norm_mul, Real.norm_eq_abs (gaussPeak V c (z - x)),
      abs_of_nonneg (gaussPeak_nonneg hc.le _)]
  have hint : Integrable (Function.uncurry fun (z : V) (x : V) => ψ z * gaussPeak V c (z - x))
      (volume.prod μ) := by
    rw [integrable_prod_iff]
    · refine ⟨Filter.Eventually.of_forall fun z => ?_, ?_⟩
      · refine Integrable.of_bound
          (C := ‖ψ z‖ * (c ^ finrank ℝ V * Real.pi ^ (finrank ℝ V / 2 : ℝ)))
          ((by fun_prop : Continuous fun x : V => ψ z * gaussPeak V c (z - x)).aestronglyMeasurable)
          (Filter.Eventually.of_forall fun x => ?_)
        show ‖ψ z * gaussPeak V c (z - x)‖ ≤ _
        rw [norm_mul, Real.norm_eq_abs (gaussPeak V c (z - x)),
          abs_of_nonneg (gaussPeak_nonneg hc.le _)]
        exact mul_le_mul_of_nonneg_left (gaussPeak_le hc.le _) (norm_nonneg _)
      · simp only [Function.uncurry_apply_pair]
        simp_rw [hnorm]
        exact (hψ.norm.mul (continuous_regDensity μ hc.le)).integrable_of_hasCompactSupport
          (hψs.norm.mul_right)
    · exact (by fun_prop : Continuous fun p : V × V =>
        ψ p.1 * gaussPeak V c (p.1 - p.2)).aestronglyMeasurable
  have := integral_integral_swap hint
  unfold regDensity
  calc ∫ z, ψ z * ∫ x, gaussPeak V c (z - x) ∂μ
      = ∫ z, ∫ x, ψ z * gaussPeak V c (z - x) ∂μ := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
        exact (integral_const_mul _ _).symm
    _ = ∫ x, (∫ z, ψ z * gaussPeak V c (z - x)) ∂μ := this
    _ = _ := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
        exact integral_congr_ae (Filter.Eventually.of_forall fun z => mul_comm _ _)

end KineticAleksandrovChallenge
