/-
Copyright (c) 2026 Adam Benenson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam Benenson
-/

module

public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import RellichKondrachov.Analysis.FunctionalSpaces.Sobolev.Euclidean.TranslationEstimateH1
public import RellichKondrachov.Analysis.FunctionalSpaces.Sobolev.Euclidean.L2Compactness.FrechetKolmogorov
public import RellichKondrachov.Analysis.FunctionalSpaces.Sobolev.Euclidean.L2Compactness.Kernels
public import RellichKondrachov.Analysis.FunctionalSpaces.Sobolev.Euclidean.L2Compactness.TranslationIntegral

@[expose] public section

namespace RellichKondrachov.Analysis.FunctionalSpaces.Sobolev.Euclidean

open MeasureTheory Set

open scoped ENNReal

noncomputable section

section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E]

/-- Borel σ-algebra on the model space `E`. -/
local instance instMeasurableSpaceRellich : MeasurableSpace E := borel E

local instance instBorelSpaceRellich : BorelSpace E := ⟨rfl⟩

local instance instFactOneLeTwoSobolevEuclideanRellich : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

/-- The subspace of `H¹(volume)` whose `L²` component is (a.e.) supported in `K`.

We model “supported in `K`” as belonging to the closed range of the extension-by-zero map
`Lp(volume.restrict K) →ₗᵢ Lp(volume)`. -/
noncomputable def h1On (K : Set E) (hKm : MeasurableSet K) :
    Submodule ℝ (↥(h1 (μ := (volume : Measure E)) (E := E))) :=
  Submodule.comap
    (h1ToL2 (μ := (volume : Measure E)) (E := E)).toLinearMap
    (LinearMap.range
      ((MeasureTheory.Lp.extendByZeroₗᵢ
          (μ := (volume : Measure E)) (E := ℝ) (p := (2 : ℝ≥0∞)) (s := K) hKm).toLinearMap))

/-- The inclusion `h1On K → L²(volume)` as a continuous linear map. -/
noncomputable def h1OnToL2 (K : Set E) (hKm : MeasurableSet K) :
    ↥(h1On K hKm) →L[ℝ] E →₂[(volume : Measure E)] ℝ :=
  (h1ToL2 (μ := (volume : Measure E)) (E := E)).comp (h1On K hKm).subtypeL

/-- Euclidean Rellich–Kondrachov compactness (Lebesgue): on a fixed compact support `K`, the
inclusion `H¹ → L²` is a compact operator. -/
theorem isCompactOperator_h1OnToL2 {K : Set E} (_hK : IsCompact K) (hKm : MeasurableSet K) :
    IsCompactOperator (h1OnToL2 (E := E) K hKm) := by
  classical
  let H1vol : Type _ := ↥(h1 (μ := volume) (E := E))
  let T : ↥(h1On (E := E) K hKm) →L[ℝ] E →₂[volume] ℝ :=
    h1OnToL2 (E := E) K hKm
  let A : Set (MeasureTheory.Lp ℝ 2 (volume.restrict K)) :=
    {u |
      L2Compactness.extendByZeroL2 (E := E) (K := K) hKm u ∈
        T '' Metric.closedBall 0 1}
  let C : ℝ :=
    ‖h1ToL2 (μ := volume) (E := E)‖
  have hCnonneg : 0 ≤ C := by
    positivity
  refine ⟨closure (T '' Metric.closedBall 0 1), by
      have : IsCompact
          (closure (L2Compactness.extendByZeroL2 (E := E) (K := K) hKm '' A)) :=
      L2Compactness.isCompact_closure_extendByZeroL2_image_of_forall_exists_translationIntegral_small
        (E := E) (K := K) (hK := _hK)
        (hKm := hKm) hCnonneg (by
            intro u hu
            rcases hu with ⟨x, hx, hxEq⟩
            have hx' : ‖(x : H1vol)‖ ≤ (1 : ℝ) := by
              -- `h1On` inherits the ambient norm, so this is definitional.
              change ‖x‖ ≤ (1 : ℝ)
              simpa only [Metric.mem_closedBall,dist_zero_right x] using hx
            have hnorm_ext :
                ‖L2Compactness.extendByZeroL2 (E := E) (K := K) hKm u‖ = ‖u‖ :=
              L2Compactness.norm_extendByZeroL2 (E := E) (K := K) hKm u
            simpa [Metric.closedBall, dist_eq_norm] using by
                have : ‖L2Compactness.extendByZeroL2 (E := E) (K := K) hKm u‖ ≤ C := by
                  simpa [hxEq] using show ‖T x‖ ≤ C by
                      have hTx : ‖T x‖ ≤ C * ‖(x : H1vol)‖ := by
                        have h :=
                          (h1ToL2 (μ := volume) (E := E)).le_opNorm (x : H1vol)
                        simpa [T, h1OnToL2, C] using h
                      nlinarith
                linarith) (by
            intro ε hε
            have hδ : 0 < ε / 2 := by linarith
            rcases
                show ∃ ψ : E → ℝ, Continuous ψ ∧ HasCompactSupport ψ ∧ (∀ x, 0 ≤ ψ x) ∧ ∫ x, ψ x ∂(volume : Measure E) = 1 ∧ tsupport ψ ⊆ Metric.ball (0 : E) (ε / 2) by
                    classical
                    -- Start from a smooth bump supported in `ball 0 deltaLoss` with value `1` at `0`.
                    rcases exists_contDiff_tsupport_subset (n := ⊤)
                      (E := E) (s := Metric.ball 0 (ε / 2)) (x := 0) (Metric.ball_mem_nhds _ hδ) with
                      ⟨f, hf_tsupp, hf_cs, hf_smooth, hf_range, hf0⟩
                    have hf_nonneg : ∀ x, 0 ≤ f x := by
                      intro x
                      exact (show f x ∈ Set.Icc 0 1 by grind).1
                    have hIpos :
                        0 < ∫ x, f x ∂volume := by
                      simpa using
                        Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (μ := volume)
                          hf_smooth.continuous hf_cs hf_nonneg (by positivity)
                    set I : ℝ := ∫ x, f x ∂volume
                    have hI0 : I ≠ 0 := ne_of_gt hIpos
                    have hIpos' : 0 < I := by omega
                    -- Normalize: `ψ = I⁻¹ • f`.
                    let ψ : E → ℝ := fun x => I⁻¹ * f x
                    have hψc : Continuous ψ := by
                      fun_prop
                    have hψcs : HasCompactSupport ψ := by
                      exact
                        HasCompactSupport.smul_left (f := fun _x : E => I⁻¹) (f' := f) hf_cs
                    have hψ0 : ∀ x, 0 ≤ ψ x := by
                      intro x
                      have hInv : 0 ≤ I⁻¹ := by
                        positivity
                      simpa [ψ] using mul_nonneg hInv (hf_nonneg x)
                    have hψint : ∫ x, ψ x ∂volume = 1 := by
                      have : ∫ x, ψ x ∂volume = I⁻¹ * I := by
                        -- Pull out the constant scalar.
                        simpa [ψ, I] using
                          MeasureTheory.integral_const_mul (μ := volume) (r := I⁻¹) (f := f)
                      grind
                    have hψ_tsupp : tsupport ψ ⊆ Metric.ball 0 (ε / 2) := (show tsupport ψ ⊆ tsupport f by simpa [ψ, smul_eq_mul] using tsupport_smul_subset_right (f := fun _x : E => I⁻¹) (g := f)).trans hf_tsupp
                    grind with
              ⟨ψ, hψc, hψcs, hψ0, hψint, hψsupp⟩
            refine ⟨ψ, hψc, hψcs, hψ0, hψint, ?_⟩
            intro u huA
            rcases huA with ⟨x, hx, hxEq⟩
            have hbound :=
              L2Compactness.integral_norm_sq_translateL2_sub_le_sq_of_tsupport_subset_ball
                (E := E) (ψ := ψ) hψc hψcs hψ0 hψint (deltaLoss := ε / 2) (η := ε / 2) (le_of_lt hδ) hψsupp (T x) (by
                    intro t ht
                    have hgrad_le_one :
                        ‖h1ToL2Grad (μ := volume) (E := E) x‖ ≤ 1 :=
                      (show ‖h1ToL2Grad (μ := (volume : Measure E)) (E := E) (x : H1vol)‖ ≤ ‖(x : H1vol)‖ by
                          let V : Type _ := (E →₂[(volume : Measure E)] ℝ) × (E →₂[(volume : Measure E)] E)
                          simpa [h1ToL2Grad, V] using norm_snd_le (x := ((x : H1vol) : V))).trans (by
                          change ‖x‖ ≤ (1 : ℝ)
                          simpa only [Metric.mem_closedBall,dist_zero_right x] using hx)
                    refine (show ‖(translateL2 (μ := volume) (-t)) (T x) - T x‖ ≤ ‖t‖ * ‖h1ToL2Grad (μ := volume) (E := E) x‖ by simpa [T, h1OnToL2, hxEq] using by simpa [neg_neg] using norm_translateL2_sub_h1ToL2_le (μ := volume) (E := E) (-t) x).trans ?_
                    have :
                        ‖t‖ * ‖h1ToL2Grad (μ := volume) (E := E) x‖ ≤ ε / 2 * 1 := by
                      refine (mul_le_mul_of_nonneg_right (le_of_lt (by
                            simpa [Metric.ball, dist_eq_norm, mem_ofPred_eq] using ht)) (norm_nonneg _)).trans ?_
                      gcongr
                    linarith)
            simpa [hxEq] using hbound)
      simpa [show T '' Metric.closedBall 0 1 = L2Compactness.extendByZeroL2 (E := E) (K := K) hKm '' A by
          ext y
          constructor
          · intro hy
            rcases hy with ⟨x, hx, rfl⟩
            rcases by
                have hxmem := x.property
                dsimp [h1On] at hxmem
                change
                    (h1ToL2 (μ := volume) (E := E)).toLinearMap
                          x ∈
                      LinearMap.range
                        ((MeasureTheory.Lp.extendByZeroₗᵢ
                              (μ := volume) (E := ℝ)
                              (p := 2)
                              (s := K) hKm).toLinearMap)
                exact hxmem with ⟨u, hu⟩
            have hTx : T x = L2Compactness.extendByZeroL2 (E := E) (K := K) hKm u := by
              calc
                _ = h1ToL2 (μ := volume) (E := E) (x : H1vol) := by
                      simp [T, h1OnToL2]
                _ = _ := by
                      simpa using (show (MeasureTheory.Lp.extendByZeroₗᵢ (μ := volume) (E := ℝ) (p := 2) (s := K) hKm) u = h1ToL2 (μ := volume) (E := E) (x : H1vol) by simpa using hu).symm
                _ = _ := by
                      simpa using
                        (L2Compactness.extendByZeroL2_eq_extendByZeroₗᵢ (E := E) (K := K) hKm u).symm
            refine ⟨u, ?_, hTx.symm⟩
            exact ⟨x, hx, hTx⟩
          · intro hy
            rcases hy with ⟨u, huA, rfl⟩
            exact huA] using this, ?_⟩
  exact Filter.mem_of_superset
    (Metric.ball_mem_nhds (x := 0) (ε := 1) (by norm_num)) (by
        intro x hx
        refine subset_closure ?_
        refine ⟨x, ?_, rfl⟩
        exact Metric.ball_subset_closedBall hx)
