/-
Copyright (c) 2026 Adam Benenson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam Benenson
-/

module

public import RellichKondrachov.Analysis.FunctionalSpaces.Sobolev.Euclidean.Translation
public import RellichKondrachov.Analysis.FunctionalSpaces.Sobolev.Euclidean.TranslationEstimate
public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import Mathlib.MeasureTheory.Measure.Prod

@[expose] public section

namespace RellichKondrachov.Analysis.FunctionalSpaces.Sobolev.Euclidean

open MeasureTheory Set

open scoped ENNReal

noncomputable section

section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Borel σ-algebra on the model space `E`. -/
local instance instMeasurableSpaceTranslationEstimateL2 :
    MeasurableSpace E := borel E

local instance instBorelSpaceTranslationEstimateL2 :
    BorelSpace E := ⟨rfl⟩

local instance instOpensMeasurableSpaceTranslationEstimateL2 :
    OpensMeasurableSpace E := by
  infer_instance

local instance instMeasurableAddTranslationEstimateL2 : MeasurableAdd E := by
  infer_instance

variable (μ : Measure E) [μ.IsAddRightInvariant] [IsFiniteMeasureOnCompacts μ] [SFinite μ]

private abbrev μI : Measure ℝ := volume.restrict (Set.Icc 0 1)

private lemma lintegral_rpow_two_le_lintegral_rpow_two
    {g : ℝ → ℝ≥0∞} (hg : AEMeasurable g μI) :
    (∫⁻ t, g t ∂ μI) ^ (2 : ℝ) ≤ ∫⁻ t, g t ^ (2 : ℝ) ∂ μI := by
  -- Hölder with `g * 1` gives `∫ g ≤ (∫ g^2)^(1/2) * (∫ 1^2)^(1/2)`.
  have hHolder :
      ∫⁻ t, g t ∂(μI : Measure ℝ) ≤
        (∫⁻ t, g t ^ (2 : ℝ) ∂(μI : Measure ℝ)) ^ (1 / (2 : ℝ)) *
          (∫⁻ _t : ℝ, (1 : ℝ≥0∞) ^ (2 : ℝ) ∂(μI : Measure ℝ)) ^ (1 / (2 : ℝ)) := by
    simpa [Pi.mul_apply] using
      ENNReal.lintegral_mul_le_Lp_mul_Lq (μ := (μI : Measure ℝ)) (show (2 : ℝ).HolderConjugate (2 : ℝ) by
          refine (Real.holderConjugate_iff).2 ?_
          grind)
        hg (aemeasurable_const : AEMeasurable (fun _t => (1 : ℝ≥0∞)) (μI : Measure ℝ))
  have h1 : (∫⁻ _t : ℝ, (1 : ℝ≥0∞) ^ (2 : ℝ) ∂(μI : Measure ℝ)) ^ (1 / (2 : ℝ)) = (1 : ℝ≥0∞) := by
    -- `μI` has total mass `1`, and `1^2 = 1`.
    simp
  have h :
      ∫⁻ t, g t ∂(μI : Measure ℝ) ≤
        (∫⁻ t, g t ^ (2 : ℝ) ∂(μI : Measure ℝ)) ^ (1 / (2 : ℝ)) := by
    grind
  -- Raise to the power `2` and simplify `((A)^(1/2))^2 = A`.
  simpa [ENNReal.rpow_mul] using (ENNReal.rpow_le_rpow h (show 0 ≤ (2 : ℝ) by norm_num)).trans_eq (by
    have : 1 / 2 * 2 = (1 : ℝ) := by norm_num
    simpa [this] using
      (ENNReal.rpow_mul
        (∫⁻ t, g t ^ 2 ∂μI)
        (1 / 2) 2).symm)

/-- Real-norm form of `enorm_translateL2_sub_toL2_le`. -/
lemma norm_translateL2_sub_toL2_le (a : E) (f : ↥(C1c (E := E))) :
    ‖translateL2 (μ := μ) (F := ℝ) a (toL2 (μ := μ) (E := E) f) -
        toL2 (μ := μ) (E := E) f‖ ≤
      ‖a‖ * ‖toL2Grad (μ := μ) (E := E) f‖ := by
  have h := show ‖translateL2 (μ := μ) (F := ℝ) a (toL2 (μ := μ) (E := E) f) - toL2 (μ := μ) (E := E) f‖ₑ ≤ ‖a‖ₑ * ‖toL2Grad (μ := μ) (E := E) f‖ₑ by
      classical
      -- Reduce to an `eLpNorm` inequality on representatives.
      have hL2 :
          ‖translateL2 (μ := μ) (F := ℝ) a (toL2 (μ := μ) (E := E) f) -
              toL2 (μ := μ) (E := E) f‖ₑ =
            MeasureTheory.eLpNorm (fun x => (f.1 (x + a) - f.1 x)) 2 μ := by
        -- Both terms agree a.e. with the underlying pointwise translation.
        have hsub :
            (translateL2 (μ := μ) (F := ℝ) a (toL2 (μ := μ) (E := E) f) -
                  toL2 (μ := μ) (E := E) f : E →₂[μ] ℝ) =ᵐ[μ]
              fun x => f.1 (x + a) - f.1 x := by
          filter_upwards [Lp.coeFn_sub
            (translateL2 (μ := μ) (F := ℝ) a (toL2 (μ := μ) (E := E) f))
            (toL2 (μ := μ) (E := E) f), by
                exact (translateL2_ae_eq (μ := μ) (F := ℝ) a (toL2 (μ := μ) (E := E) f)).trans (by
                    exact
                      Measure.QuasiMeasurePreserving.ae_eq_comp
                        (MeasureTheory.measurePreserving_add_right μ a).quasiMeasurePreserving ((memLp_of_mem_C1c (μ := μ) (E := E) f.2).coeFn_toLp)), show toL2 (μ := μ) (E := E) f =ᵐ[μ] f.1 from (memLp_of_mem_C1c (μ := μ) (E := E) f.2).coeFn_toLp] with x hxsub hx1 hx2
          simpa [hx1, hx2, Pi.sub_apply] using hxsub
        -- Convert the `Lp` norm to `eLpNorm` and rewrite using a.e. equality.
        let d : E →₂[μ] ℝ :=
          translateL2 (μ := μ) (F := ℝ) a (toL2 (μ := μ) (E := E) f) - toL2 (μ := μ) (E := E) f
        have hd0 : (‖d‖ₑ : ℝ≥0∞) = MeasureTheory.eLpNorm (fun x : E => (d : E → ℝ) x) (2 : ℝ≥0∞) μ := by
          simp [MeasureTheory.Lp.enorm_def]
        have hd1 :
            MeasureTheory.eLpNorm (fun x : E => (d : E → ℝ) x) (2 : ℝ≥0∞) μ =
              MeasureTheory.eLpNorm (fun x : E => f.1 (x + a) - f.1 x) (2 : ℝ≥0∞) μ :=
          MeasureTheory.eLpNorm_congr_ae (μ := μ) (p := (2 : ℝ≥0∞)) (by grind)
        grind
      have hGrad :
          ‖toL2Grad (μ := μ) (E := E) f‖ₑ =
            MeasureTheory.eLpNorm (grad (E := E) f.1) 2 μ := (show ‖toL2Grad (μ := μ) (E := E) f‖ₑ = MeasureTheory.eLpNorm (toL2Grad (μ := μ) (E := E) f) (2 : ℝ≥0∞) μ by simp [MeasureTheory.Lp.enorm_def]).trans (MeasureTheory.eLpNorm_congr_ae (μ := μ) (p := (2 : ℝ≥0∞)) ((memLp_grad_of_mem_C1c (μ := μ) (E := E) f.2).coeFn_toLp))
      -- Prove the `eLpNorm` inequality by squaring, using Tonelli and measure-preserving translation.
      have hCore :
          MeasureTheory.eLpNorm (fun x => f.1 (x + a) - f.1 x) 2 μ ≤
            ‖a‖ₑ * MeasureTheory.eLpNorm (grad (E := E) f.1) (2 : ℝ≥0∞) μ := by
        -- Expand the definition of `eLpNorm` at exponent `2`.
        have h2_ne0 : (2 : ℝ≥0∞) ≠ 0 := by simp
        have h2_netop : (2 : ℝ≥0∞) ≠ (⊤ : ℝ≥0∞) := by simp
        have hf_meas := (memLp_of_mem_C1c (μ := μ) (E := E) f.2).aestronglyMeasurable
        rw [MeasureTheory.eLpNorm_eq_lintegral_rpow_enorm_toReal h2_ne0 h2_netop (by
            exact (hf_meas.comp_quasiMeasurePreserving
                  (MeasureTheory.measurePreserving_add_right μ a).quasiMeasurePreserving).sub hf_meas),
          MeasureTheory.eLpNorm_eq_lintegral_rpow_enorm_toReal h2_ne0 h2_netop ((memLp_grad_of_mem_C1c (μ := μ) (E := E) f.2).aestronglyMeasurable),
          ENNReal.toReal_ofNat]
        -- It suffices to compare the squared integrals.
        have hsq := show ∫⁻ x, ‖f.1 (x + a) - f.1 x‖ₑ ^ (2 : ℝ) ∂μ ≤ ‖a‖ₑ ^ (2 : ℝ) * ∫⁻ x, ‖grad (E := E) f.1 x‖ₑ ^ (2 : ℝ) ∂μ by
            have hpt :
                ∀ x : E,
                  ‖f.1 (x + a) - f.1 x‖ₑ ^ (2 : ℝ) ≤
                    ‖a‖ₑ ^ (2 : ℝ) *
                      ∫⁻ t, ‖grad (E := E) f.1 (x + t • a)‖ₑ ^ (2 : ℝ) ∂(μI : Measure ℝ) := by
              intro x
              have h0 := show ‖f.1 (x + a) - f.1 x‖ₑ ≤ ‖a‖ₑ * ∫⁻ t in Set.Icc (0 : ℝ) 1, ‖grad (E := E) f.1 (x + t • a)‖ₑ by
                  have hf := f.2.1
                  have hCont :
                      ContDiffOn ℝ 1 (fun t : ℝ => f.1 (x + t • a)) (Set.Icc (0 : ℝ) 1) := by
                    -- `t ↦ x + t • a` is `C^∞`; compose with `f`.
                    fun_prop
                  refine (show ‖f.1 (x + a) - f.1 x‖ₑ ≤ ∫⁻ t in Set.Icc (0 : ℝ) 1, ‖deriv (fun t : ℝ => f.1 (x + t • a)) t‖ₑ by
                      simpa using
                        enorm_sub_le_lintegral_deriv_of_contDiffOn_Icc (f := fun t : ℝ => f.1 (x + t • a))
                          (a := (0 : ℝ)) (b := 1) hCont (by exact zero_le_one)).trans ?_
                  have :
                      ∫⁻ t in Set.Icc (0 : ℝ) 1, ‖deriv (fun t : ℝ => f.1 (x + t • a)) t‖ₑ ≤
                        ∫⁻ t in Set.Icc (0 : ℝ) 1, ‖a‖ₑ * ‖grad (E := E) f.1 (x + t • a)‖ₑ := lintegral_mono_ae (show (fun t : ℝ => ‖deriv (fun t : ℝ => f.1 (x + t • a)) t‖ₑ) ≤ᵐ[Measure.restrict volume (Set.Icc (0 : ℝ) 1)] fun t : ℝ => ‖a‖ₑ * ‖grad (E := E) f.1 (x + t • a)‖ₑ by
                        refine ae_of_all _ fun t => ?_
                        simpa [line, mul_assoc, mul_left_comm, mul_comm] using
                          show ‖deriv (fun t => f.1 (line (x := x) (a := a) t)) t‖ₑ ≤ ‖a‖ₑ * ‖grad (E := E) f.1 (line (x := x) (a := a) t)‖ₑ by
                              have :=
                                enorm_fderiv_apply_le_enorm_grad_mul
                                   (f := f.1) (x := line (x := x) (a := a) t) (a := a)
                              simpa [(show HasDerivAt (fun t => f.1 (line (x := x) (a := a) t)) (fderiv ℝ f.1 (line (x := x) (a := a) t) a) t by
                                    have hf' : HasFDerivAt f.1 (fderiv ℝ f.1 (line (x := x) (a := a) t)) (line (x := x) (a := a) t) :=
                                      (hf.differentiable one_ne_zero).differentiableAt.hasFDerivAt
                                    exact
                                      HasFDerivAt.comp_hasDerivAt_of_eq t hf' (HasDerivAt.const_add x (by simpa [one_smul] using (hasDerivAt_id t).smul_const a)) rfl).deriv,
                                mul_comm, mul_left_comm, mul_assoc] using this)
                  refine this.trans ?_
                  exact le_of_eq <| by
                    simpa [mul_assoc] using
                      MeasureTheory.lintegral_const_mul (μ := volume.restrict (Set.Icc 0 1)) (r := ‖a‖ₑ)
                        (f := fun t => ‖grad (E := E) f.1 (x + t • a)‖ₑ) (by
                            have hgradCont : Continuous (grad (E := E) f.1) := continuous_grad (E := E) (f := f.1) (by
                              -- `ContDiff` gives continuity of `grad`.
                              exact hf)
                            fun_prop)
              -- Square both sides and apply Cauchy–Schwarz in `t`.
              have hcs :
                  (∫⁻ t, ‖grad (E := E) f.1 (x + t • a)‖ₑ ∂(μI : Measure ℝ)) ^ (2 : ℝ) ≤
                    ∫⁻ t, ‖grad (E := E) f.1 (x + t • a)‖ₑ ^ (2 : ℝ) ∂(μI : Measure ℝ) := by
                refine lintegral_rpow_two_le_lintegral_rpow_two  ?_
                -- measurability from continuity of `grad`.
                have hgrad : Continuous (grad (E := E) f.1) := continuous_grad (E := E) (f := f.1) f.2.1
                fun_prop
              -- Combine and rewrite.
              calc
                ‖f.1 (x + a) - f.1 x‖ₑ ^ (2 : ℝ)
                    ≤ _ := show ‖f.1 (x + a) - f.1 x‖ₑ ^ (2 : ℝ) ≤ (‖a‖ₑ * ∫⁻ t, ‖grad (E := E) f.1 (x + t • a)‖ₑ ∂(μI : Measure ℝ)) ^ (2 : ℝ) by gcongr
                _ = ‖a‖ₑ ^ (2 : ℝ) *
                    (∫⁻ t, ‖grad (E := E) f.1 (x + t • a)‖ₑ
                      ∂(μI : Measure ℝ)) ^ (2 : ℝ) := by
                    simpa using
                      ENNReal.mul_rpow_of_nonneg ‖a‖ₑ
                        (∫⁻ t, ‖grad (E := E) f.1 (x + t • a)‖ₑ
                          ∂(μI : Measure ℝ))
                        (show 0 ≤ (2 : ℝ) by norm_num)
                _ ≤ ‖a‖ₑ ^ (2 : ℝ) *
                    ∫⁻ t, ‖grad (E := E) f.1 (x + t • a)‖ₑ ^ (2 : ℝ)
                      ∂(μI : Measure ℝ) := by
                    gcongr
                _ = _ := rfl
            let F : E × ℝ → ℝ≥0∞ :=
              fun z => ‖grad (E := E) f.1 (z.1 + z.2 • a)‖ₑ ^ (2 : ℝ)
            have hmeas :
                AEMeasurable
                  F (μ.prod (μI : Measure ℝ)) := ((show Measurable fun r => r ^ (2 : ℝ) by fun_prop).comp (by exact ((continuous_grad (E := E) (f := f.1) f.2.1).comp (by fun_prop)).measurable.enorm)).aemeasurable
            have hTonelli :
                ∫⁻ x, ∫⁻ t, ‖grad (E := E) f.1 (x + t • a)‖ₑ ^ (2 : ℝ) ∂(μI : Measure ℝ) ∂μ =
                  ∫⁻ t, ∫⁻ x, ‖grad (E := E) f.1 (x + t • a)‖ₑ ^ (2 : ℝ) ∂μ ∂(μI : Measure ℝ) := by
              -- Tonelli in both orders, via the product measure.
              have hprod :
                  ∫⁻ z, F z ∂μ.prod (μI : Measure ℝ) =
                    ∫⁻ x, ∫⁻ t, F (x, t) ∂(μI : Measure ℝ) ∂μ :=
                MeasureTheory.lintegral_prod (μ := μ) (ν := (μI : Measure ℝ)) F hmeas
              have hprod_symm :
                  ∫⁻ z, F z ∂μ.prod (μI : Measure ℝ) =
                    ∫⁻ t, ∫⁻ x, F (x, t) ∂μ ∂(μI : Measure ℝ) :=
                MeasureTheory.lintegral_prod_symm (μ := μ) (ν := (μI : Measure ℝ)) F hmeas
              grind
            have hShift :
                ∫⁻ t, ∫⁻ x, ‖grad (E := E) f.1 (x + t • a)‖ₑ ^ (2 : ℝ) ∂μ ∂(μI : Measure ℝ) =
                  ∫⁻ t, ∫⁻ x, ‖grad (E := E) f.1 x‖ₑ ^ (2 : ℝ) ∂μ ∂(μI : Measure ℝ) := by
              refine MeasureTheory.lintegral_congr fun t => ?_
              -- Change of variables `x ↦ x + t•a`.
              simpa [Function.comp, add_assoc] using
                (MeasureTheory.measurePreserving_add_right μ (t • a)).lintegral_comp (μ := μ) (ν := μ)
                  (f := fun x => ‖grad (E := E) f.1 x‖ₑ ^ (2 : ℝ)) (by
                      have hgrad : Continuous (grad (E := E) f.1) := continuous_grad (E := E) (f := f.1) f.2.1
                      fun_prop)
            calc
              _
                  ≤ ∫⁻ x, ‖a‖ₑ ^ (2 : ℝ) *
                        ∫⁻ t, ‖grad (E := E) f.1 (x + t • a)‖ₑ ^ (2 : ℝ) ∂(μI : Measure ℝ) ∂μ := by
                    refine MeasureTheory.lintegral_mono ?_
                    omega
              _ = ‖a‖ₑ ^ (2 : ℝ) *
                    ∫⁻ x, ∫⁻ t, ‖grad (E := E) f.1 (x + t • a)‖ₑ ^ (2 : ℝ) ∂(μI : Measure ℝ) ∂μ := by
                    -- Pull out the constant using `lintegral_const_mul''`.
                    have hInner :
                        AEMeasurable
                          (fun x : E =>
                            ∫⁻ t, ‖grad (E := E) f.1 (x + t • a)‖ₑ ^ (2 : ℝ) ∂(μI : Measure ℝ)) μ := by
                      -- Measurability of the inner integral follows
                      -- from `hmeas` via
                      -- `AEMeasurable.lintegral_prod_right'`.
                      simpa [F] using hmeas.lintegral_prod_right' (μ := μ) (ν := (μI : Measure ℝ))
                    simpa [mul_assoc] using
                      MeasureTheory.lintegral_const_mul'' (μ := μ) (r := ‖a‖ₑ ^ (2 : ℝ))
                        (f := fun x : E =>
                          ∫⁻ t, ‖grad (E := E) f.1 (x + t • a)‖ₑ ^ (2 : ℝ) ∂(μI : Measure ℝ)) hInner
              _ = ‖a‖ₑ ^ (2 : ℝ) *
                    ∫⁻ t, ∫⁻ x, ‖grad (E := E) f.1 (x + t • a)‖ₑ ^ (2 : ℝ) ∂μ ∂(μI : Measure ℝ) := by
                    grind
              _ = ‖a‖ₑ ^ (2 : ℝ) *
                    ∫⁻ t, ∫⁻ x, ‖grad (E := E) f.1 x‖ₑ ^ (2 : ℝ) ∂μ ∂(μI : Measure ℝ) := by
                    grind
              _ = ‖a‖ₑ ^ (2 : ℝ) * ∫⁻ x, ‖grad (E := E) f.1 x‖ₑ ^ (2 : ℝ) ∂μ := by
                    simp
        -- Take the `1/2` power on both sides and simplify.
        simpa [by
            calc
              _ = _ :=
                congrArg (fun r => r ^ (2 : ℝ)⁻¹) (show ‖a‖ₑ ^ 2 = ‖a‖ₑ ^ (2 : ℝ) by simp)
              _ = _ := by
                have := (ENNReal.rpow_mul ‖a‖ₑ (2 : ℝ) ((2 : ℝ)⁻¹)).symm
                simpa [show (2 : ℝ) * (2 : ℝ)⁻¹ = 1 by norm_num, ENNReal.rpow_one] using this, mul_assoc, mul_left_comm, mul_comm] using show (∫⁻ x, ‖f.1 (x + a) - f.1 x‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) ≤ (‖a‖ₑ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) * (∫⁻ x, ‖grad (E := E) f.1 x‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) by
                    simpa [ENNReal.mul_rpow_of_nonneg, show 0 ≤ 1 / (2 : ℝ) by nlinarith,
                      mul_assoc, mul_left_comm, mul_comm] using show (∫⁻ x, ‖f.1 (x + a) - f.1 x‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) ≤ (‖a‖ₑ ^ (2 : ℝ) * ∫⁻ x, ‖grad (E := E) f.1 x‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) by gcongr
      -- Finish: translate back to the original `L²` norms.
      -- (The final `simp` is safe since we have explicit `eLpNorm` equalities above.)
      grind
  have hB_ne_top : ‖a‖ₑ * ‖toL2Grad (μ := μ) (E := E) f‖ₑ ≠ ⊤ := by
    refine ENNReal.mul_ne_top ?_ (by simp)
    simp
  simpa  using show (‖translateL2 (μ := μ) (F := ℝ) a (toL2 (μ := μ) (E := E) f) - toL2 (μ := μ) (E := E) f‖ₑ).toReal ≤ (‖a‖ₑ * ‖toL2Grad (μ := μ) (E := E) f‖ₑ).toReal by gcongr
