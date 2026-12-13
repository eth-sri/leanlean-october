module

public import HypoellipticAleksandrov.KineticAleksandrov.Reconstruction.FourierInversion
public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Probability.Kernel.Disintegration.StandardBorel
public import PDEFoundation.Ambient.Basis
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.MeasurableIntegral

/-!
# Minkowski's integral inequality

For σ-finite measures `m` on `α` and `ν` on `β`, a jointly measurable `F : α → β → ℝ≥0∞` and
`1 < p`,
`(∫⁻ y, (∫⁻ ξ, F y ξ ∂ν)^p ∂m)^(1/p) ≤ ∫⁻ ξ, (∫⁻ y, F y ξ^p ∂m)^(1/p) ∂ν`
(`minkowski_integral`).  The proof is the standard duality argument (`minkowski_aux`), valid when
the left-hand side is finite, together with a truncation to finite-measure boxes and bounded
values (`trunc`) and monotone convergence.
-/

@[expose] public noncomputable section

open MeasureTheory Filter Set
open scoped ENNReal

namespace HypoellipticAleksandrov.KineticAleksandrov.Reconstruction

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {m : Measure α} {ν : Measure β}

/-- Minkowski's inequality when the left-hand side is finite (duality argument). -/
lemma minkowski_aux [SFinite m] [SFinite ν] {p : ℝ} (hp : 1 < p) {F : α → β → ℝ≥0∞}
    (hF : Measurable (Function.uncurry F))
    (hA : ∫⁻ y, (∫⁻ ξ, F y ξ ∂ν) ^ p ∂m ≠ ∞) :
    (∫⁻ y, (∫⁻ ξ, F y ξ ∂ν) ^ p ∂m) ^ (1 / p) ≤
      ∫⁻ ξ, (∫⁻ y, F y ξ ^ p ∂m) ^ (1 / p) ∂ν := by
  set I : α → ℝ≥0∞ := fun y => ∫⁻ ξ, F y ξ ∂ν with hI
  set A := ∫⁻ y, I y ^ p ∂m with hAdef
  set B := ∫⁻ ξ, (∫⁻ y, F y ξ ^ p ∂m) ^ (1 / p) ∂ν with hBdef
  have hq := Real.HolderConjugate.conjExponent hp
  set q := p.conjExponent with hqdef
  have hq0 := hq.symm.pos
  have hpq : 1 / p + 1 / q = 1 := by simpa using hq.inv_add_inv_eq_one
  have hq1 : p - 1 = p / q := by
    have := hq.inv_add_inv_eq_one
    field_simp at this ⊢
    linarith
  have hIpow : Measurable fun y => I y ^ (p - 1) := (hF.lintegral_prod_right').pow_const _
  have hpq' : (p - 1) * q = p := by rw [hq1]; field_simp
  have hFy : ∀ y, Measurable (F y) := fun y => hF.comp measurable_prodMk_left
  have hFξ : ∀ ξ, Measurable fun y => F y ξ := fun ξ => hF.comp measurable_prodMk_right
  have hNm : Measurable fun ξ => (∫⁻ y, F y ξ ^ p ∂m) ^ (1 / p) := by
    have : Measurable fun z : β × α => F z.2 z.1 ^ p := (hF.comp measurable_swap).pow_const p
    exact (this.lintegral_prod_right').pow_const _
  have key : A ≤ A ^ (1 / q) * B := by
    calc A = ∫⁻ y, I y ^ (p - 1) * I y ∂m := by
          refine lintegral_congr fun y => ?_
          conv_lhs => rw [show p = p - 1 + 1 by ring]
          rw [ENNReal.rpow_add_of_nonneg _ _ (by linarith) (by linarith), ENNReal.rpow_one]
      _ = ∫⁻ y, ∫⁻ ξ, I y ^ (p - 1) * F y ξ ∂ν ∂m := by
          refine lintegral_congr fun y => ?_
          rw [lintegral_const_mul _ (hFy y)]
      _ = ∫⁻ ξ, ∫⁻ y, I y ^ (p - 1) * F y ξ ∂m ∂ν := by
          refine lintegral_lintegral_swap ?_
          exact ((hIpow.comp measurable_fst).mul hF).aemeasurable
      _ ≤ ∫⁻ ξ, (∫⁻ y, F y ξ ^ p ∂m) ^ (1 / p) * A ^ (1 / q) ∂ν := by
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
    rw [← ENNReal.mul_le_mul_iff_right ((ENNReal.rpow_pos (pos_iff_ne_zero.2 hA0) hA).ne') (ENNReal.rpow_ne_top_of_nonneg hq'.le hA)]
    calc A ^ (1 / q) * A ^ (1 / p) = A := hsplit.symm
      _ ≤ _ := key

/-- Truncation of a jointly measurable function to finite-measure boxes and bounded values. -/
def trunc (m : Measure α) (ν : Measure β) [SigmaFinite m] [SigmaFinite ν]
    (F : α → β → ℝ≥0∞) (n : ℕ) (y : α) (ξ : β) : ℝ≥0∞ :=
  (spanningSets m n ×ˢ spanningSets ν n).indicator (fun q => min (F q.1 q.2) n) (y, ξ)

section Trunc

variable [SigmaFinite m] [SigmaFinite ν] {F : α → β → ℝ≥0∞}

/-- The truncation is jointly measurable. -/
lemma measurable_trunc (hF : Measurable (Function.uncurry F)) (n : ℕ) :
    Measurable (Function.uncurry (trunc m ν F n)) := (hF.min measurable_const).indicator
    ((measurableSet_spanningSets m n).prod (measurableSet_spanningSets ν n))

/-- The truncation is dominated by `F`. -/
lemma trunc_le (n : ℕ) (y : α) (ξ : β) : trunc m ν F n y ξ ≤ F y ξ := by
  unfold trunc
  by_cases h : (y, ξ) ∈ spanningSets m n ×ˢ spanningSets ν n
  · rw [Set.indicator_of_mem h]; exact min_le_left _ _
  · rw [Set.indicator_of_notMem h]; exact zero_le

section
variable (y : α) (ξ : β)

/-- The truncation is monotone in `n`. -/
lemma trunc_mono : Monotone fun n => trunc m ν F n y ξ := by
  intro a b hab
  show trunc m ν F a y ξ ≤ trunc m ν F b y ξ
  unfold trunc
  by_cases h : (y, ξ) ∈ spanningSets m a ×ˢ spanningSets ν a
  · have h2 : (y, ξ) ∈ spanningSets m b ×ˢ spanningSets ν b :=
      ⟨spanningSets_mono hab h.1, spanningSets_mono hab h.2⟩
    simp [*]
  · rw [Set.indicator_of_notMem h]; exact zero_le

end

/-- The truncated Minkowski left-hand side is finite. -/
lemma lintegral_trunc_ne_top {p : ℝ} (hp : 0 < p) (n : ℕ) :
    ∫⁻ y, (∫⁻ ξ, trunc m ν F n y ξ ∂ν) ^ p ∂m ≠ ∞ := by
  set c : ℝ≥0∞ := n * ν (spanningSets ν n) with hc
  have hI : ∀ y, ∫⁻ ξ, trunc m ν F n y ξ ∂ν ≤ (spanningSets m n).indicator (fun _ => c) y := by
    intro y
    by_cases hy : y ∈ spanningSets m n
    · rw [Set.indicator_of_mem hy]
      calc ∫⁻ ξ, trunc m ν F n y ξ ∂ν
          ≤ ∫⁻ ξ, (spanningSets ν n).indicator (fun _ => n) ξ ∂ν := by
            refine lintegral_mono fun ξ => ?_
            unfold trunc
            by_cases hξ : ξ ∈ spanningSets ν n
            · rw [Set.indicator_of_mem (show (y, ξ) ∈ spanningSets m n ×ˢ spanningSets ν n from
                ⟨hy, hξ⟩), Set.indicator_of_mem hξ]
              exact min_le_right _ _
            · rw [Set.indicator_of_notMem (hξ ·.2)]; exact zero_le
        _ = c := by
            rw [lintegral_indicator_const (measurableSet_spanningSets ν n), hc]
    · rw [Set.indicator_of_notMem hy]
      have : ∀ ξ, trunc m ν F n y ξ = 0 := fun ξ => Set.indicator_of_notMem (hy ·.1) _
      simp [this]
  refine ne_top_of_le_ne_top (b := ∫⁻ y, (spanningSets m n).indicator (fun _ => c ^ p) y ∂m) ?_ ?_
  · rw [lintegral_indicator_const (measurableSet_spanningSets m n)]
    exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hp.le
      (ENNReal.mul_ne_top (ENNReal.natCast_ne_top n) (measure_spanningSets_lt_top ν n).ne))
      (measure_spanningSets_lt_top m n).ne
  · refine lintegral_mono fun y => ?_
    refine (ENNReal.rpow_le_rpow (hI y) hp.le).trans ?_
    by_cases hy : y ∈ spanningSets m n
    · rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy]
    · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy, ENNReal.zero_rpow_of_pos hp]

end Trunc

end HypoellipticAleksandrov.KineticAleksandrov.Reconstruction

/-!
# Fourier inversion on the native carrier `PDE.Vec d`

This module transports `eq_withDensity_invDensity` from the Euclidean space
`EuclideanSpace ℝ (Fin d)` to the project's coordinate carrier `PDE.Vec d = Fin d → ℝ` with the
product Lebesgue measure and the dot product `PDE.vecDot`.  A finite measure `μ` on `ℝ^d` whose
Fourier transform `ξ ↦ ∫ e^{-i ξ·x} dμ(x)` is integrable has the continuous nonnegative density
`z ↦ (2π)^{-d} Re ∫ e^{i ξ·z} μ̂(ξ) dξ`, bounded by `(2π)^{-d} ‖μ̂‖₁`.
-/

open MeasureTheory Complex Filter Topology
open scoped ENNReal

namespace HypoellipticAleksandrov.KineticAleksandrov.Reconstruction

variable {d : ℕ}

/-- The Fourier transform `ξ ↦ ∫ e^{-i ξ·x} dμ(x)` of a measure on `ℝ^d`. -/
def vecFourier (μ : Measure (PDE.Vec d)) (ξ : PDE.Vec d) : ℂ :=
  ∫ x, cexp (-((PDE.vecDot ξ x : ℝ) * I)) ∂μ

/-- The Fourier-inversion integral `∫ e^{i ξ·z} φ(ξ) dξ` on `ℝ^d`. -/
def vecInvIntegral (φ : PDE.Vec d → ℂ) (z : PDE.Vec d) : ℂ :=
  ∫ ξ, cexp (I * ((PDE.vecDot ξ z : ℝ) : ℂ)) * φ ξ

/-- The inversion density `(2π)^{-d} Re ∫ e^{i ξ·z} μ̂(ξ) dξ` of a measure on `ℝ^d`. -/
def vecInvDensity (μ : Measure (PDE.Vec d)) (z : PDE.Vec d) : ℝ :=
  ((2 * Real.pi) ^ d)⁻¹ * (vecInvIntegral (vecFourier μ) z).re

/-- The coordinate equivalence `ℝ^d ≃ EuclideanSpace ℝ (Fin d)`. -/
abbrev toEuclid (d : ℕ) : PDE.Vec d ≃ᵐ EuclideanSpace ℝ (Fin d) :=
  MeasurableEquiv.toLp 2 (PDE.Vec d)

/-- The Euclidean inner product of coordinate vectors is `PDE.vecDot`. -/
lemma inner_toLp (ξ x : PDE.Vec d) :
    inner ℝ (WithLp.toLp 2 ξ : EuclideanSpace ℝ (Fin d)) (WithLp.toLp 2 x) = PDE.vecDot ξ x := Finset.sum_congr rfl fun i _ => mul_comm _ _

section
variable (μ : Measure (PDE.Vec d))

/-- The Fourier transform on `ℝ^d` agrees with that of the pushforward to Euclidean space. -/
lemma vecFourier_eq (ξ : PDE.Vec d) :
    measureFourier (μ.map (toEuclid d)) (WithLp.toLp 2 ξ) = vecFourier μ ξ := by
  unfold measureFourier vecFourier
  rw [(toEuclid d).measurableEmbedding.integral_map]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp [toEuclid, MeasurableEquiv.toLp_apply, inner_toLp]

section
variable (z : PDE.Vec d)

/-- The inversion integral agrees with that of the pushforward to Euclidean space. -/
lemma invIntegral_eq :
    invIntegral (measureFourier (μ.map (toEuclid d))) (WithLp.toLp 2 z) =
      vecInvIntegral (vecFourier μ) z := by
  unfold invIntegral vecInvIntegral
  rw [← (PiLp.volume_preserving_toLp (Fin d)).integral_comp
    (toEuclid d).measurableEmbedding]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
  simp [inner_toLp, vecFourier_eq]

/-- The inversion density agrees with that of the pushforward to Euclidean space. -/
lemma invDensity_eq :
    invDensity (μ.map (toEuclid d)) (WithLp.toLp 2 z) = vecInvDensity μ z := by
  unfold invDensity vecInvDensity
  rw [invIntegral_eq, finrank_euclideanSpace_fin]

end

/-- Integrability of the Fourier transform is preserved by the coordinate equivalence. -/
lemma integrable_vecFourier_iff :
    Integrable (measureFourier (μ.map (toEuclid d))) ↔ Integrable (vecFourier μ) := by
  rw [← (PiLp.volume_preserving_toLp (Fin d)).integrable_comp_emb
    (toEuclid d).measurableEmbedding]
  refine integrable_congr (Filter.Eventually.of_forall fun ξ => ?_)
  exact vecFourier_eq μ ξ

/-- The `L^1` norm of the Fourier transform is preserved by the coordinate equivalence. -/
lemma integral_norm_vecFourier :
    ∫ ξ, ‖measureFourier (μ.map (toEuclid d)) ξ‖ = ∫ ξ, ‖vecFourier μ ξ‖ := by
  rw [← (PiLp.volume_preserving_toLp (Fin d)).integral_comp (toEuclid d).measurableEmbedding]
  exact integral_congr_ae (Filter.Eventually.of_forall fun ξ => by
    simp [vecFourier_eq])

end

section Inversion

variable (μ : Measure (PDE.Vec d)) [IsFiniteMeasure μ] (hφ : Integrable (vecFourier μ))
include hφ

/-- The inversion density is bounded by `(2π)^{-d} ‖μ̂‖₁`. -/
theorem vecInvDensity_le z :
    vecInvDensity μ z ≤ ((2 * Real.pi) ^ d)⁻¹ * ∫ ξ, ‖vecFourier μ ξ‖ := by
  have h := invDensity_le (μ.map (toEuclid d)) ((integrable_vecFourier_iff μ).2 hφ)
    (WithLp.toLp 2 z)
  rwa [invDensity_eq, integral_norm_vecFourier, finrank_euclideanSpace_fin] at h

/-- Fourier inversion on `ℝ^d`: a finite measure with integrable Fourier transform has the
density `vecInvDensity μ` with respect to Lebesgue measure. -/
theorem eq_withDensity_vecInvDensity :
    μ = volume.withDensity (fun z => ENNReal.ofReal (vecInvDensity μ z)) := by
  ext S hS
  have he := (toEuclid d).measurableEmbedding
  have h1 : μ S = (μ.map (toEuclid d)) (toEuclid d '' S) := by
    rw [he.map_apply, (toEuclid d).injective.preimage_image]
  rw [h1, eq_withDensity_invDensity (μ.map (toEuclid d)) ((integrable_vecFourier_iff μ).2 hφ), withDensity_apply _ (he.measurableSet_image.2 hS), withDensity_apply _ hS]
  calc ∫⁻ a in toEuclid d '' S, ENNReal.ofReal (invDensity (μ.map (toEuclid d)) a)
      = ∫⁻ a in S, ENNReal.ofReal (invDensity (μ.map (toEuclid d)) (toEuclid d a)) :=
        ((PiLp.volume_preserving_toLp (Fin d)).setLIntegral_comp_emb he
          (fun a => ENNReal.ofReal (invDensity (μ.map (toEuclid d)) a)) S).symm
    _ = _ := setLIntegral_congr_fun hS fun z _ => by
        simp [toEuclid, MeasurableEquiv.toLp_apply, invDensity_eq]

end Inversion

end HypoellipticAleksandrov.KineticAleksandrov.Reconstruction

/-!
# Disintegration and jointly measurable Fourier representatives

Step Lemma 5.2 of the reconstruction lemma.  A finite measure
`Γ` on `Y × ℝ^d` whose `Y`-marginal is `g dm` disintegrates as
`Γ(dy dz) = g(y) π_y(dz) m(dy)` with probability kernel `π = Γ.condKernel`.  The representatives
`k̃^ξ(y) = g(y) ∫ e^{-i ξ·z} π_y(dz)` of the Fourier-marginal densities are jointly measurable in
`(ξ, y)` and continuous in `ξ`; for every `ξ` they agree `m`-almost everywhere with the
hypothesised density `k^ξ`, so all `L^p` norms and the constant `𝖧` are unchanged; and the height
`H(y) = (2π)^{-d} ∫ |k̃^ξ(y)| dξ` is measurable.
-/

open MeasureTheory ProbabilityTheory Complex Set
open scoped ENNReal

namespace HypoellipticAleksandrov.KineticAleksandrov.Reconstruction

variable {Y : Type*} [MeasurableSpace Y] {d : ℕ}

/-- The Fourier transform `ξ ↦ ∫ e^{-i ξ·z} π_y(dz)` of the fibre measure `κ y`. -/
def fiberFourier (κ : Kernel Y (PDE.Vec d)) (ξ : PDE.Vec d) (y : Y) : ℂ :=
  ∫ z, cexp (-((PDE.vecDot ξ z : ℝ) * I)) ∂(κ y)

/-- The fibre representative `k̃^ξ(y) = g(y) ∫ e^{-i ξ·z} π_y(dz)` of the Fourier-marginal
density. -/
def fiberDensity (g : Y → ℝ≥0∞) (κ : Kernel Y (PDE.Vec d)) (ξ : PDE.Vec d) (y : Y) : ℂ :=
  ((g y).toReal : ℂ) * fiberFourier κ ξ y

/-- The fibre height `H(y) = (2π)^{-d} ∫ |k̃^ξ(y)| dξ`. -/
def fiberHeight (g : Y → ℝ≥0∞) (κ : Kernel Y (PDE.Vec d)) (y : Y) : ℝ≥0∞ :=
  ENNReal.ofReal (((2 * Real.pi) ^ d)⁻¹) * ∫⁻ ξ, ‖fiberDensity g κ ξ y‖ₑ

/-- The character `e^{-i ξ·z}` has modulus one. -/
lemma norm_exp_vecDot (ξ z : PDE.Vec d) : ‖cexp (-((PDE.vecDot ξ z : ℝ) * I))‖ = 1 := by
  rw [Complex.norm_exp]
  simp

section
variable (κ : Kernel Y (PDE.Vec d))

/-- The fibre Fourier transform is jointly measurable in `(ξ, y)`. -/
lemma measurable_fiberFourier [IsSFiniteKernel κ] :
    Measurable fun p : PDE.Vec d × Y => fiberFourier κ p.1 p.2 := by
  have hc : Continuous fun q : PDE.Vec d × PDE.Vec d =>
      cexp (-((PDE.vecDot q.1 q.2) * I)) := by
    unfold PDE.vecDot
    fun_prop
  have := ((hc.measurable.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).stronglyMeasurable).integral_kernel_prod_right'
    (κ := Kernel.prodMkLeft (PDE.Vec d) κ)
  exact this.measurable

section
variable [IsMarkovKernel κ]

/-- The fibre Fourier transform is continuous in `ξ` for fixed `y`. -/
lemma continuous_fiberFourier (y : Y) :
    Continuous fun ξ => fiberFourier κ ξ y := by
  unfold fiberFourier
  refine continuous_of_dominated (bound := fun _ => 1) (fun ξ => ?_)
    (fun ξ => Filter.Eventually.of_forall fun z => ?_) (integrable_const _)
    (Filter.Eventually.of_forall fun z => by
        unfold PDE.vecDot
        fun_prop)
  · exact Continuous.aestronglyMeasurable (by unfold PDE.vecDot; fun_prop)
  · exact (norm_exp_vecDot ξ z).le

/-- The fibre Fourier transform of a probability kernel is bounded by one. -/
lemma norm_fiberFourier_le (ξ : PDE.Vec d)
    (y : Y) : ‖fiberFourier κ ξ y‖ ≤ 1 := by
  refine (norm_integral_le_of_norm_le_const (C := 1) (Filter.Eventually.of_forall fun z =>
    (norm_exp_vecDot ξ z).le)).trans ?_
  simp

end

end

section
variable {g : Y → ℝ≥0∞}

section
variable (hg : Measurable g) (κ : Kernel Y (PDE.Vec d)) [IsSFiniteKernel κ]
include hg

/-- The fibre representatives are jointly measurable in `(ξ, y)`. -/
lemma measurable_fiberDensity :
    Measurable fun p : PDE.Vec d × Y => fiberDensity g κ p.1 p.2 :=
  (Complex.measurable_ofReal.comp (hg.comp measurable_snd).ennreal_toReal).mul
    (measurable_fiberFourier κ)

/-- The fibre representative is measurable in `y` for fixed `ξ`. -/
lemma measurable_fiberDensity_right (ξ : PDE.Vec d) :
    Measurable (fiberDensity g κ ξ) :=
  (measurable_fiberDensity hg κ).comp measurable_prodMk_left

end

/-- The fibre height is measurable. -/
lemma measurable_fiberHeight (hg : Measurable g) (κ : Kernel Y (PDE.Vec d))
    [IsSFiniteKernel κ] : Measurable (fiberHeight g κ) := by
  refine Measurable.const_mul ?_ _
  have : Measurable fun q : Y × PDE.Vec d => ‖fiberDensity g κ q.2 q.1‖ₑ :=
    ((measurable_fiberDensity hg κ).comp measurable_swap).enorm
  exact this.lintegral_prod_right'

end

section
variable {m : Measure Y} {g : Y → ℝ≥0∞}

/-- The Fourier marginal of `(m.withDensity g) ⊗ₘ κ` over `E × ℝ^d` is the integral of the
representative `k̃^ξ` over `E`. -/
lemma setIntegral_fiberDensity (hg : Measurable g)
    (hgtop : ∀ᵐ y ∂m, g y < ∞) (κ : Kernel Y (PDE.Vec d)) [IsMarkovKernel κ]
    [IsFiniteMeasure ((m.withDensity g) ⊗ₘ κ)] [SFinite m] (ξ : PDE.Vec d) {E : Set Y}
    (hE : MeasurableSet E) :
    ∫ y in E, fiberDensity g κ ξ y ∂m =
      ∫ p in E ×ˢ (univ : Set (PDE.Vec d)), cexp (-((PDE.vecDot ξ p.2 : ℝ) * I))
        ∂((m.withDensity g) ⊗ₘ κ) := by
  have hf : Measurable fun p : Y × PDE.Vec d => cexp (-((PDE.vecDot ξ p.2 : ℝ) * I)) := by
    have hc : Continuous fun z => cexp (-((PDE.vecDot ξ z) * I)) := by
      unfold PDE.vecDot
      fun_prop
    exact hc.measurable.comp measurable_snd
  rw [Measure.setIntegral_compProd hE MeasurableSet.univ ((Integrable.of_bound hf.aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun p => (norm_exp_vecDot ξ p.2).le)).integrableOn)]
  simp [Measure.restrict_univ]
  rw [setIntegral_withDensity_eq_setIntegral_toReal_smul hg
    (ae_restrict_of_ae hgtop) _ hE]
  refine setIntegral_congr_fun hE fun y _ => ?_
  rfl

/-- The density `g` of the marginal of a finite measure has finite integral. -/
lemma lintegral_ne_top_of_fst_eq
    (Γ : Measure (Y × PDE.Vec d)) [IsFiniteMeasure Γ] (hΓ : Γ.fst = m.withDensity g) :
    ∫⁻ y, g y ∂m ≠ ∞ := by
  have h : (m.withDensity g) univ = Γ.fst univ := by rw [hΓ]
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h
  rw [h]
  exact measure_ne_top _ _

end

/-- **Step Lemma 5.2.**  Let `Γ` be a finite measure on
`Y × ℝ^d` with `Y`-marginal `g dm`, and suppose that for each `ξ` the measure
`E ↦ ∫_{E × ℝ^d} e^{-i ξ·z} dΓ` has density `k ξ` with respect to `m`.  Then
`Γ = (g dm) ⊗ π` for the probability kernel `π = Γ.condKernel`; the representatives
`k̃^ξ(y) = g(y) ∫ e^{-i ξ·z} π_y(dz)` are jointly measurable in `(ξ, y)`, continuous in `ξ`, and
for each `ξ` equal `k ξ` `m`-almost everywhere, so every `L^p` norm of `k ξ` and the integral of
the `L^γ` norms are unchanged; the height `H` is measurable. -/
theorem fiber_disintegration {m} [SigmaFinite m] Γ
    [IsFiniteMeasure Γ] {g} (hg : Measurable g) (hΓ : Γ.fst = m.withDensity g)
    (k : PDE.Vec d → Y → ℂ)
    (hk : ∀ ξ, Integrable (k ξ) m ∧ ∀ E, MeasurableSet E →
      ∫ y in E, k ξ y ∂m = ∫ p in E ×ˢ univ,
        cexp (-((PDE.vecDot ξ p.2) * I)) ∂Γ) :
    Γ = (m.withDensity g) ⊗ₘ Γ.condKernel ∧
    (∀ y, IsProbabilityMeasure (Γ.condKernel y)) ∧
    Measurable (fun p : PDE.Vec d × Y => fiberDensity g Γ.condKernel p.1 p.2) ∧
    (∀ y, Continuous fun ξ => fiberDensity g Γ.condKernel ξ y) ∧
    (∀ ξ, fiberDensity g Γ.condKernel ξ =ᵐ[m] k ξ) ∧
    (∀ ξ p, eLpNorm (fiberDensity g Γ.condKernel ξ) p m = eLpNorm (k ξ) p m) ∧
    (∀ p, ∫⁻ ξ, eLpNorm (fiberDensity g Γ.condKernel ξ) p m =
      ∫⁻ ξ, eLpNorm (k ξ) p m) ∧
    Measurable (fiberHeight g Γ.condKernel) := by
  have hdis := (Measure.disintegrate Γ Γ.condKernel).symm
  rw [hΓ] at hdis
  have hg1 := lintegral_ne_top_of_fst_eq Γ hΓ
  have hae : ∀ ξ, fiberDensity g Γ.condKernel ξ =ᵐ[m] k ξ := by
    intro ξ
    refine ae_eq_of_forall_setIntegral_eq_of_sigmaFinite
      (fun s _ _ => ((integrable_toReal_of_lintegral_ne_top hg.aemeasurable hg1).mono'
          (measurable_fiberDensity_right hg Γ.condKernel ξ).aestronglyMeasurable
          (Filter.Eventually.of_forall fun y => by
            unfold fiberDensity
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg]
            exact mul_le_of_le_one_right ENNReal.toReal_nonneg (norm_fiberFourier_le Γ.condKernel ξ y))).integrableOn)
      (fun s _ _ => (hk ξ).1.integrableOn) fun s hs _ => ?_
    have : IsFiniteMeasure (m.withDensity g ⊗ₘ Γ.condKernel) := by rw [← hdis]; infer_instance
    rw [setIntegral_fiberDensity hg (ae_lt_top hg hg1) _ ξ hs, (hk ξ).2 s hs, ← hdis]
  refine ⟨hdis, fun y => inferInstance, measurable_fiberDensity hg _,
    fun y => continuous_const.mul (continuous_fiberFourier _ y), hae,
    fun ξ p => eLpNorm_congr_ae (hae ξ), fun p => ?_, measurable_fiberHeight hg _⟩
  exact lintegral_congr fun ξ => eLpNorm_congr_ae (hae ξ)

end HypoellipticAleksandrov.KineticAleksandrov.Reconstruction

/-!
# Minkowski bound for the fibre height

Step Lemma 5.2 of the reconstruction lemma.  With the jointly
measurable representatives `k̃^ξ(y)` of `fiber_disintegration` and
`H(y) = (2π)^{-d} ∫ |k̃^ξ(y)| dξ`, Minkowski's integral inequality gives
`‖H‖_{L^γ(m)} ≤ 𝖧 = (2π)^{-d} ∫ ‖k^ξ‖_{L^γ(m)} dξ`.  If `𝖧 < ∞`, then `H(y) < ∞` for `m`-almost
every `y`, and `ξ ↦ k̃^ξ(y)` is integrable for almost every `y`.
-/

open MeasureTheory ProbabilityTheory Complex Set
open scoped ENNReal

namespace HypoellipticAleksandrov.KineticAleksandrov.Reconstruction

variable {Y : Type*} [MeasurableSpace Y] {d : ℕ}

section
variable {m : Measure Y}

/-- The `L^γ(m)` norm of the fibre height is the Minkowski integral of the `L^γ` norms of the
Fourier representatives, for any measurable `g` and Markov kernel `κ`. -/
lemma eLpNorm_fiberHeight_le [SigmaFinite m] {g : Y → ℝ≥0∞}
    (hg : Measurable g) (κ : Kernel Y (PDE.Vec d)) [IsMarkovKernel κ] {γ : ℝ} (hγ : 1 < γ) :
    eLpNorm (fiberHeight g κ) (ENNReal.ofReal γ) m ≤
      ENNReal.ofReal (((2 * Real.pi) ^ d)⁻¹) *
        ∫⁻ ξ, eLpNorm (fiberDensity g κ ξ) (ENNReal.ofReal γ) m := by
  have hγ0 : 0 < γ := by linarith
  have hp0 : ENNReal.ofReal γ ≠ 0 := by simpa using hγ0
  have hpT : ENNReal.ofReal γ ≠ ∞ := ENNReal.ofReal_ne_top
  set c : ℝ≥0∞ := ENNReal.ofReal (((2 * Real.pi) ^ d)⁻¹) with hc
  set F : Y → PDE.Vec d → ℝ≥0∞ := fun y ξ => ‖fiberDensity g κ ξ y‖ₑ with hF
  have hFm : Measurable (Function.uncurry F) :=
    ((measurable_fiberDensity hg κ).comp measurable_swap).enorm
  have hmink := by
    let ν := (volume : Measure (PDE.Vec d))
    have hp0 : 0 < γ := by linarith
    set B := ∫⁻ ξ, (∫⁻ y, F y ξ ^ γ ∂m) ^ (1 / γ) ∂ν with hB
    have hGm := measurable_trunc (m := m) (ν := ν) hFm
    have hI : ∀ y, ⨆ n, ∫⁻ ξ, trunc m ν F n y ξ ∂ν = ∫⁻ ξ, F y ξ ∂ν := by
      intro y
      have hmeas : ∀ n, Measurable fun ξ => trunc m ν F n y ξ :=
        fun n => (hGm n).comp measurable_prodMk_left
      have := lintegral_iSup (μ := ν) hmeas (fun a b hab ξ => trunc_mono y ξ hab)
      rw [← this]
      exact lintegral_congr fun ξ => by
          refine le_antisymm (iSup_le fun n => trunc_le n y ξ) ?_
          refine le_of_forall_lt fun c hc => ?_
          obtain ⟨N, hN⟩ := mem_iUnion.1 (by simp : y ∈ ⋃ n, spanningSets m n)
          obtain ⟨N', hN'⟩ := mem_iUnion.1 (by simp :
            ξ ∈ ⋃ n, spanningSets ν n)
          obtain ⟨k, hk⟩ := ENNReal.exists_nat_gt (hc.trans_le le_top).ne
          have hmem : (y, ξ) ∈ spanningSets m (max (max N N') k) ×ˢ spanningSets ν (max (max N N') k) :=
            ⟨spanningSets_mono (le_trans (le_max_left _ _) (le_max_left _ _)) hN,
              spanningSets_mono (le_trans (le_max_right _ _) (le_max_left _ _)) hN'⟩
          refine lt_of_lt_of_le ?_ (le_iSup _ (max (max N N') k))
          unfold trunc
          rw [Set.indicator_of_mem hmem]
          exact lt_min hc (hk.trans_le (by exact_mod_cast le_max_right _ _))
    have hA : ∫⁻ y, (∫⁻ ξ, F y ξ ∂ν) ^ γ ∂m =
        ⨆ n, ∫⁻ y, (∫⁻ ξ, trunc m ν F n y ξ ∂ν) ^ γ ∂m := by
      rw [← lintegral_iSup]
      · refine lintegral_congr fun y => ?_
        rw [← hI]
        exact (ENNReal.monotone_rpow_of_nonneg hp0.le).map_iSup_of_continuousAt
          ENNReal.continuous_rpow_const.continuousAt (ENNReal.zero_rpow_of_pos hp0)
      · intro n
        exact ((hGm n).lintegral_prod_right').pow_const _
      · intro a b hab y
        exact ENNReal.rpow_le_rpow (lintegral_mono fun ξ => trunc_mono y ξ hab) hp0.le
    have hAB := iSup_le (by
        intro n
        have h2 : ∫⁻ ξ, (∫⁻ y, trunc m ν F n y ξ ^ γ ∂m) ^ (1 / γ) ∂ν ≤ B := by
          refine lintegral_mono fun ξ => ?_
          refine ENNReal.rpow_le_rpow (lintegral_mono fun y => ?_) (by positivity)
          exact ENNReal.rpow_le_rpow (trunc_le n y ξ) hp0.le
        have h3 := ENNReal.rpow_le_rpow ((minkowski_aux hγ (hGm n) (lintegral_trunc_ne_top hp0 n)).trans h2) hp0.le
        rwa [← ENNReal.rpow_mul, one_div, inv_mul_cancel₀ hp0.ne', ENNReal.rpow_one] at h3)
    rw [← hA] at hAB
    have := ENNReal.rpow_le_rpow hAB (show 0 ≤ 1 / γ by positivity)
    rwa [← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne', ENNReal.rpow_one] at this
  have hnorm : ∀ ξ, eLpNorm (fiberDensity g κ ξ) (ENNReal.ofReal γ) m =
      (∫⁻ y, F y ξ ^ γ ∂m) ^ (1 / γ) := by
    intro ξ
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hpT
      (measurable_fiberDensity_right hg κ ξ).aestronglyMeasurable, ENNReal.toReal_ofReal hγ0.le]
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hpT (measurable_fiberHeight hg κ).aestronglyMeasurable,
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

/-- A function in `L^γ` with `γ > 0` is finite almost everywhere. -/
lemma ae_lt_top_of_eLpNorm_lt_top {H : Y → ℝ≥0∞} (hH : Measurable H) {γ : ℝ}
    (hγ : 0 < γ) (h : eLpNorm H (ENNReal.ofReal γ) m < ∞) : ∀ᵐ y ∂m, H y < ∞ := by
  have hp0 : ENNReal.ofReal γ ≠ 0 := by simpa using hγ
  rw [eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top hp0 ENNReal.ofReal_ne_top
    hH.aestronglyMeasurable, ENNReal.toReal_ofReal hγ.le] at h
  filter_upwards [(ae_lt_top (hH.enorm.pow_const γ) h.ne)] with y hy
  rw [enorm_eq_self] at hy
  by_contra hcon
  rw [not_lt, top_le_iff] at hcon
  rw [hcon, ENNReal.top_rpow_of_pos hγ] at hy
  exact lt_irrefl _ hy

/-- **Step Lemma 5.2.**  Under the hypotheses of
`fiber_disintegration`, Minkowski's integral inequality gives
`‖H‖_{L^γ(m)} ≤ 𝖧 = (2π)^{-d} ∫ ‖k ξ‖_{L^γ(m)} dξ`.  If `𝖧 < ∞` then `H(y) < ∞` and
`ξ ↦ k̃^ξ(y)` is integrable for `m`-almost every `y`. -/
theorem fiber_height_minkowski [SigmaFinite m] Γ
    [IsFiniteMeasure Γ] {g} (hg : Measurable g) (hΓ : Γ.fst = m.withDensity g)
    (k : PDE.Vec d → Y → ℂ)
    (hk : ∀ ξ, Integrable (k ξ) m ∧ ∀ E, MeasurableSet E →
      ∫ y in E, k ξ y ∂m = ∫ p in E ×ˢ univ,
        cexp (-((PDE.vecDot ξ p.2) * I)) ∂Γ)
    {γ} (hγ : 1 < γ) :
    eLpNorm (fiberHeight g Γ.condKernel) (ENNReal.ofReal γ) m ≤
        ENNReal.ofReal (((2 * Real.pi) ^ d)⁻¹) *
          ∫⁻ ξ, eLpNorm (k ξ) (ENNReal.ofReal γ) m ∧
      (ENNReal.ofReal (((2 * Real.pi) ^ d)⁻¹) *
          ∫⁻ ξ, eLpNorm (k ξ) (ENNReal.ofReal γ) m < ∞ →
        ∀ᵐ y ∂m, fiberHeight g Γ.condKernel y < ∞ ∧
          Integrable (fun ξ => fiberDensity g Γ.condKernel ξ y)) := by
  obtain ⟨-, -, -, -, -, -, hnorm, hHm⟩ := fiber_disintegration Γ hg hΓ k hk
  have hle := eLpNorm_fiberHeight_le (m := m) hg Γ.condKernel hγ
  rw [hnorm (ENNReal.ofReal γ)] at hle
  refine ⟨hle, fun hfin => ?_⟩
  filter_upwards [ae_lt_top_of_eLpNorm_lt_top hHm (by linarith) (lt_of_le_of_lt hle hfin)] with y hy
  refine ⟨hy, ⟨(continuous_const.mul (continuous_fiberFourier _ y)).aestronglyMeasurable, ?_⟩⟩
  have : ∫⁻ ξ, ‖fiberDensity g Γ.condKernel ξ y‖ₑ < ∞ := by
    unfold fiberHeight at hy
    rcases ENNReal.mul_lt_top_iff.1 hy with ⟨_, h⟩ | h | h
    · exact h
    · refine absurd h ?_
      have := Real.pi_pos
      simpa using (by positivity : 0 < ((2 * Real.pi) ^ d)⁻¹)
    · rw [h]; exact ENNReal.zero_lt_top
  exact this

end

end HypoellipticAleksandrov.KineticAleksandrov.Reconstruction

/-!
# Fourier inversion on a fibre

Step Lemma 5.2 of the reconstruction lemma.  For `m`-almost every `y`
with `g(y) < ∞` and `H(y) < ∞`, the finite measure `g(y) π_y` on `ℝ^d` has the integrable Fourier
transform `ξ ↦ k̃^ξ(y)`, hence (Fourier inversion, `eq_withDensity_vecInvDensity`) the nonnegative
density `G(y, ·)` bounded by `H(y)`, with integral `g(y)`; consequently
`∫ G(y, z)^q dz ≤ H(y)^{q-1} g(y)`.  The inverse integral is jointly measurable, and
`Γ` has the density `G` with respect to `m ⊗ Leb`.
-/

open MeasureTheory ProbabilityTheory Complex Set
open scoped ENNReal

namespace HypoellipticAleksandrov.KineticAleksandrov.Reconstruction

variable {Y : Type*} [MeasurableSpace Y] {d : ℕ}

/-- The fibre density `G(y, z) = (2π)^{-d} Re ∫ e^{i ξ·z} k̃^ξ(y) dξ` obtained by Fourier
inversion. -/
def fiberInversionDensity (g : Y → ℝ≥0∞) (κ : Kernel Y (PDE.Vec d)) (p : Y × PDE.Vec d) :
    ℝ≥0∞ :=
  ENNReal.ofReal (((2 * Real.pi) ^ d)⁻¹ *
    (vecInvIntegral (fun ξ => fiberDensity g κ ξ p.1) p.2).re)

/-- The Fourier transform of `g(y) • κ y` is the fibre representative `k̃^ξ(y)`. -/
lemma vecFourier_smul_kernel (κ : Kernel Y (PDE.Vec d)) (g : Y → ℝ≥0∞) (y : Y)
    (ξ : PDE.Vec d) : vecFourier ((g y) • κ y) ξ = fiberDensity g κ ξ y := by
  unfold vecFourier fiberDensity fiberFourier
  simp

/-- **Step Lemma 5.2.**  Under the hypotheses of the reconstruction
lemma, the fibre inversion density `G` is jointly measurable, `Γ` has density `G` with respect to
`m ⊗ Leb`, and for `m`-almost every `y` one has `G(y, ·) ≤ H(y)`, `∫ G(y, z) dz = g(y)` and
`∫ G(y, z)^q dz ≤ H(y)^{q-1} g(y)`. -/
theorem fiber_inversion {m} [SigmaFinite m] Γ
    [IsFiniteMeasure Γ] {g} (hg : Measurable g) (hΓ : Γ.fst = m.withDensity g)
    (k : PDE.Vec d → Y → ℂ)
    (hk : ∀ ξ, Integrable (k ξ) m ∧ ∀ E, MeasurableSet E →
      ∫ y in E, k ξ y ∂m = ∫ p in E ×ˢ univ,
        cexp (-((PDE.vecDot ξ p.2) * I)) ∂Γ)
    {γ q : ℝ} (hγ : 1 < γ) (hq : 1 < q)
    (hH : ENNReal.ofReal (((2 * Real.pi) ^ d)⁻¹) *
      ∫⁻ ξ, eLpNorm (k ξ) (ENNReal.ofReal γ) m < ∞) :
    Measurable (fiberInversionDensity g Γ.condKernel) ∧
      Γ = (m.prod volume).withDensity (fiberInversionDensity g Γ.condKernel) ∧
      ∀ᵐ y ∂m, (∀ z, fiberInversionDensity g Γ.condKernel (y, z) ≤ fiberHeight g Γ.condKernel y) ∧
        ∫⁻ z, fiberInversionDensity g Γ.condKernel (y, z) = g y ∧
        ∫⁻ z, fiberInversionDensity g Γ.condKernel (y, z) ^ q ≤
          fiberHeight g Γ.condKernel y ^ (q - 1) * g y := by
  obtain ⟨hdis, -⟩ := fiber_disintegration Γ hg hΓ k hk
  set κ := Γ.condKernel with hκ
  have hGm : Measurable (fiberInversionDensity g κ) := by
    refine ENNReal.measurable_ofReal.comp (measurable_const.mul (Complex.measurable_re.comp ?_))
    have hc : Continuous fun q : PDE.Vec d × PDE.Vec d =>
        cexp (I * ((PDE.vecDot q.1 q.2 : ℝ) : ℂ)) := by
      unfold PDE.vecDot
      fun_prop
    exact (StronglyMeasurable.integral_prod_right (f := fun (p : Y × PDE.Vec d) (ξ : PDE.Vec d) =>
      cexp (I * ((PDE.vecDot ξ p.2 : ℝ) : ℂ)) * fiberDensity g κ ξ p.1)
      ((hc.measurable.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst))).mul
        ((measurable_fiberDensity hg κ).comp (measurable_snd.prodMk
          (measurable_fst.comp measurable_fst)))).stronglyMeasurable).measurable
  have hfib : ∀ᵐ y ∂m, volume.withDensity
        (fun z => fiberInversionDensity g κ (y, z)) = (g y) • κ y ∧
      ∀ z, fiberInversionDensity g κ (y, z) ≤ fiberHeight g κ y ∧ fiberHeight g κ y < ∞ := by
    filter_upwards [(ae_lt_top hg (lintegral_ne_top_of_fst_eq Γ hΓ)), ((fiber_height_minkowski Γ hg hΓ k hk hγ).2 hH)] with y hy hy2
    obtain ⟨h1, h2⟩ :
      volume.withDensity (fun z => fiberInversionDensity g κ (y, z)) =
        (g y) • κ y ∧
      ∀ z, fiberInversionDensity g κ (y, z) ≤ fiberHeight g κ y := by
      have : IsFiniteMeasure ((g y) • κ y) :=
        ⟨by simp [hy]⟩
      have hfun :=
        funext (vecFourier_smul_kernel κ g y)
      have hφ := hy2.2
      rw [← hfun] at hφ
      have hG : ∀ z, fiberInversionDensity g κ (y, z) =
          ENNReal.ofReal (vecInvDensity ((g y) • κ y) z) := by
        intro z
        simp [fiberInversionDensity, vecInvDensity, hfun]
      refine ⟨?_, fun z => ?_⟩
      · calc volume.withDensity (fun z => fiberInversionDensity g κ (y, z))
            = volume.withDensity
                (fun z => ENNReal.ofReal (vecInvDensity ((g y) • κ y) z)) := by
              simp [hG]
          _ = (g y) • κ y := (eq_withDensity_vecInvDensity ((g y) • κ y) hφ).symm
      · rw [hG]
        refine (ENNReal.ofReal_le_ofReal (vecInvDensity_le ((g y) • κ y) hφ z)).trans (le_of_eq ?_)
        rw [fiberHeight, ENNReal.ofReal_mul (by positivity), hfun]
        congr 1
        rw [ofReal_integral_norm_eq_lintegral_enorm hy2.2]
    grind
  refine ⟨hGm, ?_, ?_⟩
  · ext S hS
    have hS' : ∀ y, MeasurableSet (Prod.mk y ⁻¹' S) := fun y => measurable_prodMk_left hS
    have hL : Γ S = ∫⁻ y, g y * κ y (Prod.mk y ⁻¹' S) ∂m := by
      rw [(congrArg (· S) hdis), Measure.compProd_apply hS,
        lintegral_withDensity_eq_lintegral_mul _ hg (Kernel.measurable_kernel_prodMk_left hS)]
      rfl
    have hR : ((m.prod volume).withDensity (fiberInversionDensity g κ)) S =
        ∫⁻ y, ∫⁻ z in Prod.mk y ⁻¹' S, fiberInversionDensity g κ (y, z) ∂volume ∂m := by
      rw [withDensity_apply _ hS, ← lintegral_indicator hS,
        lintegral_prod _ ((hGm.indicator hS).aemeasurable)]
      refine lintegral_congr fun y => ?_
      rw [← lintegral_indicator (hS' y)]
      refine lintegral_congr fun z => ?_
      rfl
    rw [hL, hR]
    refine lintegral_congr_ae ?_
    filter_upwards [hfib] with y ⟨h1, _⟩
    have := congrArg (· (Prod.mk y ⁻¹' S)) h1
    simp only [withDensity_apply _ (hS' y), Measure.smul_apply, smul_eq_mul] at this
    exact this.symm
  · filter_upwards [hfib] with y ⟨h1, h2⟩
    have hint := by
      have := congrArg (fun μ => μ univ) h1
      simp only [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
        Measure.smul_apply, measure_univ, smul_eq_mul, mul_one] at this
      exact this
    exact ⟨fun z => (h2 z).1, hint, (by
        let G := fun z => fiberInversionDensity g κ (y, z)
        let H := fiberHeight g κ y
        calc ∫⁻ z, G z ^ q ∂ℙ ≤ ∫⁻ z, H ^ (q - 1) * G z ∂ℙ := by
              refine lintegral_mono fun z => ?_
              calc G z ^ q = G z ^ (q - 1) * G z := by
                    conv_lhs => rw [show q = (q - 1) + 1 by ring]
                    rw [ENNReal.rpow_add_of_nonneg _ _ (by linarith) (by linarith), ENNReal.rpow_one]
                _ ≤ H ^ (q - 1) * G z :=
                    mul_le_mul_left (ENNReal.rpow_le_rpow ((fun z => (h2 z).1) z) (by linarith)) _
          _ = H ^ (q - 1) * (g y) := by
              rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg (by linarith) ((h2 0).2.ne)), hint])⟩

end HypoellipticAleksandrov.KineticAleksandrov.Reconstruction

/-!
# Reconstruction from the marginal and the Fourier bounds

Lemma Lemma 5.2 of the kinetic Aleksandrov paper.  Let `m` be a σ-finite measure on a
measurable space `Y` (the paper takes a Borel subset of a Euclidean space; this is a special
case) and `Γ` a finite measure on `Y × ℝ^d` whose `Y`-marginal is `g dm`.  Let `1 < q < γ`,
`(q-1)/γ + 1/q₁ = 1`, `g ∈ L^{q₁}(m)`, and suppose that for every `ξ ∈ ℝ^d` the complex measure
`E ↦ ∫_{E × ℝ^d} e^{-i ξ·z} dΓ` has a density `k^ξ` with respect to `m`, such that
`𝖧 = (2π)^{-d} ∫ ‖k^ξ‖_{L^γ(m)} dξ < ∞`.  Then `Γ` has a density `G` with respect to
`m ⊗ Leb` and `∫ G^q ≤ 𝖧^{q-1} ‖g‖_{L^{q₁}(m)}`.

The statement does not need the hypothesis `k^ξ ∈ L^γ(m)` for *every* `ξ`: finiteness of `𝖧`
suffices, so the formal statement is slightly more general than the source.
-/

open MeasureTheory ProbabilityTheory Complex Set
open scoped ENNReal

namespace HypoellipticAleksandrov.KineticAleksandrov.Reconstruction

variable {Y : Type*} [MeasurableSpace Y] {d : ℕ}

section
variable {m : Measure Y}

variable [SigmaFinite m] (Γ : Measure (Y × PDE.Vec d)) [IsFiniteMeasure Γ]

/-- **Lemma Lemma 5.2** (Reconstruction from the marginal and the Fourier bounds).

Let `m` be a σ-finite measure on `Y`, `Γ` a finite measure on `Y × ℝ^d` whose `Y`-marginal is
`g dm`, `1 < q < γ`, `(q-1)/γ + 1/q₁ = 1` and `g ∈ L^{q₁}(m)`.  Suppose that for every
`ξ ∈ ℝ^d` the complex measure `E ↦ ∫_{E × ℝ^d} e^{-i ξ·z} dΓ` has the density `k ξ ∈ L^1(m)` with
respect to `m`, and that `𝖧 = (2π)^{-d} ∫ ‖k ξ‖_{L^γ(m)} dξ < ∞`.  Then `Γ` has a measurable
density `G` with respect to `m ⊗ Leb`, and `‖G‖_{L^q}^q = ∫ G^q ≤ 𝖧^{q-1} ‖g‖_{L^{q₁}(m)} < ∞`.

The paper's `Y` (a Borel subset of a Euclidean space with its Borel `σ`-algebra) is the special
case `Y = ↥S` of an arbitrary measurable space.  Here `ℝ^d` is `PDE.Vec d = Fin d → ℝ` with
product Lebesgue measure and `ξ·z = PDE.vecDot ξ z`.
The hypothesis that each `k ξ` lies in `L^γ(m)` is not needed beyond `𝖧 < ∞`. -/
theorem reconstruction {g} (hgm : AEMeasurable g m)
    (hΓ : Γ.fst = m.withDensity g) {q γ q₁} (hq : 1 < q) (hqγ : q < γ)
    (hq₁ : (q - 1) / γ + 1 / q₁ = 1) (hgL : eLpNorm g (ENNReal.ofReal q₁) m < ∞)
    (k : PDE.Vec d → Y → ℂ)
    (hk : ∀ ξ, Integrable (k ξ) m ∧ ∀ E, MeasurableSet E →
      ∫ y in E, k ξ y ∂m = ∫ p in E ×ˢ univ,
        cexp (-((PDE.vecDot ξ p.2) * I)) ∂Γ)
    (hH : ENNReal.ofReal (((2 * Real.pi) ^ d)⁻¹) *
      ∫⁻ ξ, eLpNorm (k ξ) (ENNReal.ofReal γ) m < ∞) :
    ∃ G : Y × PDE.Vec d → ℝ≥0∞, Measurable G ∧ Γ = (m.prod volume).withDensity G ∧
      ∫⁻ p, G p ^ q ∂(m.prod volume) ≤
        (ENNReal.ofReal (((2 * Real.pi) ^ d)⁻¹) *
          ∫⁻ ξ, eLpNorm (k ξ) (ENNReal.ofReal γ) m) ^ (q - 1) *
        eLpNorm g (ENNReal.ofReal q₁) m ∧
      ∫⁻ p, G p ^ q ∂(m.prod volume) < ∞ := by
  have hae := hgm.ae_eq_mk
  rw [eLpNorm_congr_ae hae] at hgL ⊢
  let g₀ := AEMeasurable.mk g hgm
  have hγ1 := hq.trans hqγ
  have hγ0 : 0 < γ := by linarith
  have hq0 : 0 < q - 1 := by linarith
  have hq₁0 : 0 < q₁ := by
    by_contra hneg
    have h1 : 0 < (q - 1) / γ := by positivity
    have h2 : (q - 1) / γ < 1 := by rw [div_lt_one hγ0]; linarith
    have h3 := inv_nonpos.2 (not_lt.1 hneg)
    rw [← one_div] at h3
    linarith
  obtain ⟨hGm, hΓG, hfib⟩ := fiber_inversion Γ hgm.measurable_mk (hΓ.trans (withDensity_congr_ae hae)) k hk hγ1 hq hH
  set κ := Γ.condKernel with hκ
  set H := fiberHeight g₀ κ with hHdef
  have hHm : Measurable H := measurable_fiberHeight hgm.measurable_mk κ
  have hq1 : ∀ᵐ y ∂m, ∫⁻ z, fiberInversionDensity g₀ κ (y, z) ^ q ≤ H y ^ (q - 1) * g₀ y := by
    filter_upwards [hfib] with y hy using hy.2.2
  have hbound : ∫⁻ p, fiberInversionDensity g₀ κ p ^ q ∂(m.prod volume) ≤
      (ENNReal.ofReal (((2 * Real.pi) ^ d)⁻¹) *
        ∫⁻ ξ, eLpNorm (k ξ) (ENNReal.ofReal γ) m) ^ (q - 1) *
      eLpNorm g₀ (ENNReal.ofReal q₁) m := by
   calc ∫⁻ p, fiberInversionDensity g₀ κ p ^ q ∂(m.prod volume)
      = ∫⁻ y, ∫⁻ z, fiberInversionDensity g₀ κ (y, z) ^ q ∂volume ∂m :=
        lintegral_prod _ (hGm.pow_const q).aemeasurable
    _ ≤ ∫⁻ y, H y ^ (q - 1) * g₀ y ∂m := lintegral_mono_ae hq1
    _ ≤ (∫⁻ y, H y ^ γ ∂m) ^ ((q - 1) / γ) * (∫⁻ y, g₀ y ^ q₁ ∂m) ^ (1 / q₁) :=
        (by
          have hq0 : 0 < q - 1 := by linarith
          set P : ℝ := γ / (q - 1) with hP
          have hPinv : P⁻¹ = (q - 1) / γ := by rw [hP, inv_div]
          have hconj : P.HolderConjugate q₁ :=
            Real.holderConjugate_iff.2 ⟨(by bound), by rw [hPinv, one_div] at *; exact hq₁⟩
          have h := ENNReal.lintegral_mul_le_Lp_mul_Lq m hconj (hHm.pow_const (q - 1)).aemeasurable
            hgm.measurable_mk.aemeasurable
          have h2 : ∫⁻ y, (H y ^ (q - 1)) ^ P ∂m = ∫⁻ y, H y ^ γ ∂m := by
            refine lintegral_congr fun y => ?_
            rw [← ENNReal.rpow_mul, hP, mul_div_cancel₀ _ hq0.ne']
          simp only [Pi.mul_apply, h2] at h
          rwa [one_div, hPinv] at h)
    _ ≤ _ := by
        have hp0 : ENNReal.ofReal γ ≠ 0 := by simpa using hγ0
        have hp1 : ENNReal.ofReal q₁ ≠ 0 := by simpa using hq₁0
        have hHnorm : eLpNorm H (ENNReal.ofReal γ) m = (∫⁻ y, H y ^ γ ∂m) ^ (1 / γ) := by
          rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 ENNReal.ofReal_ne_top
            hHm.aestronglyMeasurable, ENNReal.toReal_ofReal hγ0.le]
          rfl
        have hgnorm : eLpNorm g₀ (ENNReal.ofReal q₁) m = (∫⁻ y, g₀ y ^ q₁ ∂m) ^ (1 / q₁) := by
          rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp1 ENNReal.ofReal_ne_top
            hgm.measurable_mk.aestronglyMeasurable, ENNReal.toReal_ofReal hq₁0.le]
          rfl
        rw [← hgnorm]
        refine mul_le_mul' ?_ le_rfl
        have : (∫⁻ y, H y ^ γ ∂m) ^ ((q - 1) / γ) = eLpNorm H (ENNReal.ofReal γ) m ^ (q - 1) := by
          rw [hHnorm, ← ENNReal.rpow_mul]
          congr 1
          field_simp
        rw [this]
        exact ENNReal.rpow_le_rpow
          ((fiber_height_minkowski Γ hgm.measurable_mk (hΓ.trans (withDensity_congr_ae hae)) k hk hγ1).1) hq0.le
  exact ⟨_, hGm, hΓG, hbound, lt_of_le_of_lt hbound
    (ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg hq0.le hH.ne) hgL)⟩

end

end HypoellipticAleksandrov.KineticAleksandrov.Reconstruction
