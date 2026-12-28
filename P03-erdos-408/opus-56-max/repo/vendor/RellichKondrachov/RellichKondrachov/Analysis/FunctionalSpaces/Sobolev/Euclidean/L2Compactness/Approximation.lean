/-
Copyright (c) 2026 Adam Benenson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam Benenson
-/

module

public import RellichKondrachov.Analysis.FunctionalSpaces.Sobolev.Euclidean.Translation
public import RellichKondrachov.Analysis.FunctionalSpaces.Sobolev.Euclidean.L2Compactness.Smoothing
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Group.Prod
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Algebra.Order.Star.Real

@[expose] public section

namespace RellichKondrachov.Analysis.FunctionalSpaces.Sobolev.Euclidean.L2Compactness

open MeasureTheory Set

open scoped ENNReal

noncomputable section

section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Borel σ-algebra on the model space `E`. -/
local instance instMeasurableSpaceApproximation : MeasurableSpace E := borel E

local instance instBorelSpaceApproximation : BorelSpace E := ⟨rfl⟩

local instance instOpensMeasurableSpaceApproximation : OpensMeasurableSpace E := by
  infer_instance

local instance instMeasurableAddApproximation : MeasurableAdd E := by
  infer_instance

local instance instMeasurableNegApproximation : MeasurableNeg E := by
  infer_instance

variable {K : Set E} (hK : IsCompact K) (hKm : MeasurableSet K)

variable (ψ : E → ℝ)

/-- The measure with density `ψ` with respect to Lebesgue measure. This will be a probability
measure once `ψ ≥ 0` and `∫ ψ = 1`. -/
noncomputable def kernelMeasure : Measure E :=
  (volume : Measure E).withDensity fun x => ENNReal.ofReal (ψ x)

lemma kernelMeasure_univ (hψc : Continuous ψ) (hψcs : HasCompactSupport ψ) (hψ0 : ∀ x, 0 ≤ ψ x)
    (hψint : ∫ x, ψ x ∂(volume : Measure E) = 1) :
    kernelMeasure (E := E) ψ Set.univ = 1 := by
  have hψi : MeasureTheory.Integrable ψ volume :=
    Continuous.integrable_of_hasCompactSupport (μ := volume) hψc hψcs
  have hψae : (MeasureTheory.ae volume).EventuallyLE 0 ψ :=
    Filter.Eventually.of_forall hψ0
  simpa [hψint] using (show kernelMeasure (E := E) ψ Set.univ = ∫⁻ x, ENNReal.ofReal (ψ x) ∂(volume : Measure E) by simp [kernelMeasure, MeasureTheory.withDensity_apply, MeasurableSet.univ]).trans (show ∫⁻ x, ENNReal.ofReal (ψ x) ∂(volume : Measure E) = ENNReal.ofReal (∫ x, ψ x ∂(volume : Measure E)) by
      symm
      exact MeasureTheory.ofReal_integral_eq_lintegral_ofReal hψi hψae)

/-- The kernel measure `kernelMeasure ψ` is a probability measure when `ψ` is a continuous,
compactly supported, nonnegative density integrating to `1`. -/
lemma isProbabilityMeasure_kernelMeasure
    (hψc : Continuous ψ) (hψcs : HasCompactSupport ψ)
    (hψ0 : ∀ x, 0 ≤ ψ x)
    (hψint : ∫ x, ψ x ∂(volume : Measure E) = 1) :
    MeasureTheory.IsProbabilityMeasure (kernelMeasure (E := E) ψ) :=
  ⟨kernelMeasure_univ  (ψ := ψ) hψc hψcs hψ0 hψint⟩

lemma integral_kernelMeasure_eq_integral_mul (hψc : Continuous ψ) (hψ0 : ∀ x, 0 ≤ ψ x)
    (g : E → ℝ) :
    ∫ x, g x ∂kernelMeasure (E := E) ψ =
      ∫ x, ψ x * g x ∂(volume : Measure E) := by
  simpa [smul_eq_mul] using show ∫ x, g x ∂kernelMeasure (E := E) ψ = ∫ x, ψ x • g x ∂(volume : Measure E) by
      refine (show ∫ x, g x ∂kernelMeasure (E := E) ψ = ∫ x, (ENNReal.ofReal (ψ x)).toReal • g x ∂volume by simpa [kernelMeasure] using (integral_withDensity_eq_integral_toReal_smul (μ := volume)
            (f := fun x => ENNReal.ofReal (ψ x)) hψc.measurable.ennreal_ofReal (by simp) g)).trans ?_
      refine integral_congr_ae ?_
      refine ae_of_all _ (fun x => ?_)
      have hx : (ENNReal.ofReal (ψ x)).toReal = ψ x :=
        ENNReal.toReal_ofReal (hψ0 x)
      grind

lemma smoothFun_eq_integral_kernelMeasure (hψc : Continuous ψ) (hψ0 : ∀ x, 0 ≤ ψ x)
    (u : MeasureTheory.Lp ℝ (2 : ℝ≥0∞) (volume.restrict K)) (x : E) :
    smoothFun (E := E) (K := K) ψ u x =
      ∫ t, extendByZeroFun (E := E) (K := K) u (x - t) ∂kernelMeasure (E := E) ψ := by
  have hconv' :
      smoothFun (E := E) (K := K) ψ u x =
        ∫ t, ψ t * extendByZeroFun (E := E) (K := K) u (x - t) ∂volume := by
    refine (show smoothFun (E := E) (K := K) ψ u x = ∫ t, (extendByZeroFun (E := E) (K := K) u) (x - t) • ψ t ∂(volume : Measure E) by simp [smoothFun, convolution_lsmul_swap]).trans ?_
    refine integral_congr_ae ?_
    refine ae_of_all _ (fun t => ?_)
    -- In `ℝ`, scalar multiplication is multiplication, so we can commute the factors.
    ring
  -- Rewrite the convolution integral as an integral against the density measure.
  grind [integral_kernelMeasure_eq_integral_mul]

lemma sq_integral_le_integral_sq_of_isProbabilityMeasure {α } [MeasurableSpace α]
    (μ : Measure α) [MeasureTheory.IsProbabilityMeasure μ] (f : α → ℝ)
    (hf : MeasureTheory.MemLp f 2 μ) :
    (∫ x, f x ∂μ) ^ 2 ≤ ∫ x, f x ^ 2 ∂μ := by
  have hvar' :
      0 ≤ ∫ x, f x ^ 2 ∂μ - (∫ x, f x ∂μ) ^ 2 := by
    simpa [ProbabilityTheory.variance_eq_sub (μ := μ) hf] using ProbabilityTheory.variance_nonneg (X := f) μ
  linarith

private lemma norm_sq_eq_integral_sq (v : (E →₂[(volume : Measure E)] ℝ)) :
    ‖v‖ ^ 2 = ∫ x, v x ^ 2 ∂(volume : Measure E) := by
  rw [show ‖v‖ ^ 2 = RCLike.re (inner ℝ v v) by simp, MeasureTheory.L2.inner_def (𝕜 := ℝ) (μ := volume) v v]
  -- For `ℝ`, `RCLike.re` is the identity and `inner` simplifies to a square.
  simp

lemma norm_sq_smoothL2_sub_extendByZeroL2_le_integral_norm_sq_translateL2_sub_extendByZeroL2
    (hψc : Continuous ψ) (hψcs : HasCompactSupport ψ) (hψ0 : ∀ x, 0 ≤ ψ x)
    (hψint : ∫ x, ψ x ∂(volume : Measure E) = 1)
    (u : MeasureTheory.Lp ℝ (2 : ℝ≥0∞) (volume.restrict K)) :
    ‖smoothL2 (E := E) (K := K) ψ hK hKm hψc hψcs u - extendByZeroL2 (E := E) (K := K) hKm u‖ ^ 2 ≤
      ∫ t,
        ‖(translateL2 (μ := (volume : Measure E)) (-t)) (extendByZeroL2 (E := E) (K := K) hKm u)
            - extendByZeroL2 (E := E) (K := K) hKm u‖ ^ 2
          ∂kernelMeasure (E := E) ψ := by
  classical
  let μ : Measure E := kernelMeasure (E := E) ψ
  have : MeasureTheory.IsProbabilityMeasure μ :=
    by grind [isProbabilityMeasure_kernelMeasure]
  have : MeasureTheory.IsFiniteMeasure μ := by infer_instance
  have : MeasureTheory.SFinite μ := by infer_instance
  let F : (E →₂[(volume : Measure E)] ℝ) := extendByZeroL2 (E := E) (K := K) hKm u
  let f : E → ℝ := extendByZeroFun (E := E) (K := K) u
  let S : (E →₂[(volume : Measure E)] ℝ) := smoothL2 (E := E) (K := K) ψ hK hKm hψc hψcs u
  have hF_ae := extendByZeroL2_ae_eq (E := E) (K := K) (hKm := hKm) u
  have hSF_ae :
      (fun x : E => (S - F) x) =ᵐ[(volume : Measure E)] fun x =>
        smoothFun (E := E) (K := K) ψ u x - f x := by
    filter_upwards [MeasureTheory.Lp.coeFn_sub S F, smoothL2_ae_eq (E := E) (K := K) (ψ := ψ) (hK := hK) (hKm := hKm) hψc hψcs u, hF_ae] with x hxsub hxS hxF
    have hxsub' : (S - F) x = S x - F x := by
      simpa using hxsub
    grind
  have hnorm_sq :
      ‖S - F‖ ^ 2 =
        ∫ x, (smoothFun (E := E) (K := K) ψ u x - f x) ^ 2 ∂(volume : Measure E) := by
    have h2 :
        ∫ x, (S - F) x ^ 2 ∂(volume : Measure E) =
          ∫ x, (smoothFun (E := E) (K := K) ψ u x - f x) ^ 2 ∂(volume : Measure E) := by
      refine MeasureTheory.integral_congr_ae ?_
      exact hSF_ae.pow_const 2
    exact (norm_sq_eq_integral_sq (E := E) (v := (S - F))).trans h2
  let h : E × E → ℝ := fun z => (f (z.1 - z.2) - f z.1) ^ 2
  have hf_mem := (MeasureTheory.memLp_congr_ae hF_ae).1 (MeasureTheory.Lp.memLp F)
  have hf_fst_sq_prod :
      MeasureTheory.Integrable (fun z : E × E => f z.1 ^ 2) ((volume : Measure E).prod μ) :=
    (MeasureTheory.Integrable.comp_measurable (μ := (volume : Measure E).prod μ) (f := Prod.fst)
      (g := fun x : E => f x ^ 2) (by
          simpa [Measure.map_fst_prod] using by
              simpa [Real.norm_eq_abs, sq_abs] using MeasureTheory.MemLp.integrable_norm_pow
                    (μ := (volume : Measure E)) (f := f) (p := 2)
                    hf_mem (by decide)) measurable_fst)
  have hsub :
      MeasureTheory.MeasurePreserving
        (fun z : E × E => (z.1 - z.2, z.2))
        ((volume : Measure E).prod μ)
        ((volume : Measure E).prod μ) :=
    MeasureTheory.measurePreserving_sub_prod (μ := (volume : Measure E)) (ν := μ)
  have hf_shift_sq_prod :
      MeasureTheory.Integrable (fun z : E × E => f (z.1 - z.2) ^ 2)
        ((volume : Measure E).prod μ) := by
    have := (hsub.integrable_comp hf_fst_sq_prod.aestronglyMeasurable).2 hf_fst_sq_prod
    exact this
  have hdom :
      MeasureTheory.Integrable (fun z : E × E => (2 : ℝ) * (f (z.1 - z.2) ^ 2 + f z.1 ^ 2))
        ((volume : Measure E).prod μ) := by
    fun_prop
  have hf_fst_aesm :
      MeasureTheory.AEStronglyMeasurable (fun z : E × E => f z.1)
        ((volume : Measure E).prod μ) := by
    have hf_map :
        MeasureTheory.AEStronglyMeasurable f
          (Measure.map Prod.fst
            ((volume : Measure E).prod μ)) := by
      simpa [Measure.map_fst_prod] using hf_mem.aestronglyMeasurable
    exact MeasureTheory.AEStronglyMeasurable.comp_measurable
      (μ := (volume : Measure E).prod μ) (f := Prod.fst)
      (g := f) hf_map measurable_fst
  have hint_h : MeasureTheory.Integrable h ((volume : Measure E).prod μ) := by
    refine MeasureTheory.Integrable.mono (μ := (volume : Measure E).prod μ) hdom (by
        have hsub' :
            MeasureTheory.AEStronglyMeasurable (fun z : E × E => f (z.1 - z.2) - f z.1)
              ((volume : Measure E).prod μ) :=
          (show MeasureTheory.AEStronglyMeasurable (fun z : E × E => f (z.1 - z.2)) ((volume : Measure E).prod μ) by
              have := MeasureTheory.AEStronglyMeasurable.comp_measurePreserving (g := fun z : E × E => f z.1)
                hf_fst_aesm hsub
              exact this).sub hf_fst_aesm
        fun_prop) ?_
    refine Filter.Eventually.of_forall ?_
    rintro ⟨x, t⟩
    have hineq :
        (f (x - t) - f x) ^ 2 ≤ (2 : ℝ) * (f (x - t) ^ 2 + f x ^ 2) := by
      -- `(a - b)^2 ≤ 2(a^2 + b^2)` as a special case of `add_sq_le`.
      simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using
        add_sq_le (a := f (x - t)) (b := -f x)
    have hnonneg : 0 ≤ (f (x - t) - f x) ^ 2 := by nlinarith
    have hsum_nonneg : 0 ≤ f (x - t) ^ 2 + f x ^ 2 := by nlinarith
    simpa [h, Real.norm_eq_abs, abs_of_nonneg hnonneg, abs_mul,
      abs_of_nonneg (show 0 ≤ (2 : ℝ) by norm_num),
      abs_of_nonneg hsum_nonneg] using hineq
  have hinterm :
      ∫ x, (smoothFun (E := E) (K := K) ψ u x - f x) ^ 2 ∂(volume : Measure E) ≤
        ∫ x, ∫ t, (f (x - t) - f x) ^ 2 ∂μ ∂(volume : Measure E) :=
    MeasureTheory.integral_mono_ae (by
        have hv_mem : MeasureTheory.MemLp (fun x : E => (S - F) x)
            2 (volume : Measure E) :=
          MeasureTheory.Lp.memLp (S - F)
        exact (show MeasureTheory.Integrable (fun x : E => (S - F) x ^ 2) (volume : Measure E) by
            simpa [Real.norm_eq_abs, sq_abs] using MeasureTheory.MemLp.integrable_norm_pow (μ := (volume : Measure E)) (f := fun x =>
                  (S - F : E →₂[(volume : Measure E)] ℝ) x) (p := 2) hv_mem (by decide)).congr (hSF_ae.pow_const 2)) (by simpa [h] using hint_h.integral_prod_left) (by
        refine Filter.Eventually.of_forall ?_
        intro x
        simpa [f, μ] using
          by
              classical
              let μ : Measure E := kernelMeasure (E := E) ψ
              have : MeasureTheory.IsProbabilityMeasure μ :=
                by grind [isProbabilityMeasure_kernelMeasure]
              have : MeasureTheory.IsFiniteMeasure μ := by infer_instance
              rcases show ∃ c : ℝ≥0∞, c ≠ ⊤ ∧ kernelMeasure (E := E) ψ ≤ c • (volume : Measure E) by
                  classical
                  obtain ⟨C, hC⟩ := hψcs.exists_bound_of_continuous hψc
                  refine ⟨ENNReal.ofReal C, by simp, ?_⟩
                  refine (Measure.le_iff).2 ?_
                  intro s hs
                  have hψle : ∀ x, ENNReal.ofReal (ψ x) ≤ ENNReal.ofReal C := by
                    intro x
                    exact ENNReal.ofReal_le_ofReal (by simpa [Real.norm_eq_abs, abs_of_nonneg (hψ0 x)] using hC x)
                  -- Unfold `withDensity` and bound the density by the constant `ENNReal.ofReal C`.
                  simp only [kernelMeasure, MeasureTheory.withDensity_apply, hs]
                  refine (show ∫⁻ x in s, ENNReal.ofReal (ψ x) ∂volume ≤ ∫⁻ x in s, ENNReal.ofReal C ∂volume by
                      refine MeasureTheory.lintegral_mono ?_
                      omega).trans ?_
                  simp with ⟨c, hc_top, hμle⟩
              let f : E → ℝ := extendByZeroFun (E := E) (K := K) u
              have hf_shift := MeasureTheory.MemLp.of_measure_le_smul
                  (μ := volume) (μ' := μ) (c := c)
                  hc_top hμle ((show MeasureTheory.MemLp f (2 : ℝ≥0∞) volume by
                      let F : (E →₂[volume] ℝ) := extendByZeroL2 (E := E) (K := K) hKm u
                      exact (MeasureTheory.memLp_congr_ae (extendByZeroL2_ae_eq (E := E) (K := K) (hKm := hKm) u)).1 (MeasureTheory.Lp.memLp F)).comp_measurePreserving (show MeasureTheory.MeasurePreserving (fun t => x - t) volume volume by
                      have hcomp : ((fun y => y + x) ∘ fun t => -t) = fun t => x - t := by
                        grind
                      have := (MeasureTheory.measurePreserving_add_right
                            (μ := (volume : Measure E)) x).comp ((volume : Measure E).measurePreserving_neg)
                      grind))
              have hg : MeasureTheory.MemLp (fun t => f _ - f x) 2 μ :=
                hf_shift.sub (MeasureTheory.memLp_const (μ := μ) (c := f x))
              have hsmooth :
                  smoothFun (E := E) (K := K) ψ u x = ∫ t, f (x - t) ∂μ := by
                grind [smoothFun_eq_integral_kernelMeasure]
              have hdiff :
                  smoothFun (E := E) (K := K) ψ u x - f x = ∫ t, f (x - t) - f x ∂μ := by
                have hconst : ∫ _t : E, f x ∂μ = f x := by
                  simp
                have :
                    ∫ t, f (x - t) ∂μ - ∫ _t : E, f x ∂μ =
                      ∫ t, f (x - t) - f x ∂μ := by
                  simpa using (MeasureTheory.integral_sub (hf_shift.integrable (by norm_num)) (MeasureTheory.integrable_const (f x))).symm
                grind
              -- Apply Jensen/variance inequality to `t ↦ f(x - t) - f(x)`.
              grind [sq_integral_le_integral_sq_of_isProbabilityMeasure])
  -- Swap the order of integration on the right-hand side.
  have hswap :
      ∫ x, ∫ t, (f (x - t) - f x) ^ 2 ∂μ ∂(volume : Measure E) =
        ∫ t, ∫ x, (f (x - t) - f x) ^ 2 ∂(volume : Measure E) ∂μ := by
    simpa using MeasureTheory.integral_integral_swap (μ := (volume : Measure E)) (ν := μ)
      (f := fun x t => (f (x - t) - f x) ^ 2) hint_h
  -- Identify the inner `x` integral with the `L²` translation norm squared.
  have hRHS_rewrite :
      ∫ t, ∫ x, (f (x - t) - f x) ^ 2 ∂(volume : Measure E) ∂μ =
        ∫ t, ‖(translateL2 (μ := (volume : Measure E)) (-t)) F - F‖ ^ 2 ∂μ := by
    simp [show (fun t : E => ∫ x, (f (x - t) - f x) ^ 2 ∂(volume : Measure E)) = fun t : E => ‖(translateL2 (μ := (volume : Measure E)) (-t)) F - F‖ ^ 2 by
        funext t
        simpa [F, f] using
          (show ‖(translateL2 (μ := (volume : Measure E)) (-t)) (extendByZeroL2 (E := E) (K := K) hKm u) - extendByZeroL2 (E := E) (K := K) hKm u‖ ^ 2 = ∫ x, (extendByZeroFun (E := E) (K := K) u (x - t) - extendByZeroFun (E := E) (K := K) u x) ^ 2 ∂(volume : Measure E) by
              classical
              let F : (E →₂[(volume : Measure E)] ℝ) := extendByZeroL2 (E := E) (K := K) hKm u
              let f : E → ℝ := extendByZeroFun (E := E) (K := K) u
              have hF_ae : (F : E → ℝ) =ᵐ[(volume : Measure E)] f :=
                extendByZeroL2_ae_eq (E := E) (K := K) (hKm := hKm) u
              -- Translate AE equality along `x ↦ x - t`.
              have htrans :
                  ((translateL2 (μ := (volume : Measure E)) (-t)) F : E → ℝ) =ᵐ[(volume : Measure E)]
                    fun x => (F : E → ℝ) (x - t) := by
                simpa [sub_eq_add_neg] using translateL2_ae_eq (μ := (volume : Measure E)) (-t) F
              have hcalc :
                  ‖(translateL2 (μ := (volume : Measure E)) (-t)) F - F‖ ^ 2 =
                    ∫ x, (f (x - t) - f x) ^ 2 ∂(volume : Measure E) := by
                exact (norm_sq_eq_integral_sq (E := E) (v := ((translateL2 (μ := (volume : Measure E)) (-t)) F - F))).trans (by
                    refine MeasureTheory.integral_congr_ae ?_
                    exact (show (fun x => ((translateL2 (μ := (volume : Measure E)) (-t)) F - F) x) =ᵐ[(volume : Measure E)] fun x => f (x - t) - f x by
                        filter_upwards [MeasureTheory.Lp.coeFn_sub ((translateL2 (μ := (volume : Measure E)) (-t)) F) F,
                          show ((translateL2 (μ := (volume : Measure E)) (-t)) F : E → ℝ) =ᵐ[(volume : Measure E)] fun x => f (x - t) by exact htrans.trans (by exact (MeasureTheory.measurePreserving_sub_right (μ := (volume : Measure E)) t).quasiMeasurePreserving.ae_eq_comp hF_ae), hF_ae] with x hxsub hx1 hx2
                        rw [show ((translateL2 (μ := (volume : Measure E)) (-t)) F - F) x = ((translateL2 (μ := (volume : Measure E)) (-t)) F) x - F x by simpa using hxsub, hx1, hx2]).pow_const 2)
              omega).symm]
  -- Assemble everything.
  linarith
