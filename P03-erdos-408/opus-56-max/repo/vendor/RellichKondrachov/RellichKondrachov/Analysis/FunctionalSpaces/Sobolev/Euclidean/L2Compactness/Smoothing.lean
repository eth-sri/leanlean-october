/-
Copyright (c) 2026 Adam Benenson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam Benenson
-/

module

public import RellichKondrachov.MeasureTheory.Function.LpSpace.Restrict
public import Mathlib.Analysis.Convolution
public import Mathlib.Topology.Algebra.Support

@[expose] public section

namespace RellichKondrachov.Analysis.FunctionalSpaces.Sobolev.Euclidean.L2Compactness

open MeasureTheory Set

open scoped ENNReal Convolution Pointwise

noncomputable section

section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Borel σ-algebra on the model space `E`. -/
local instance instMeasurableSpaceSmoothing1 : MeasurableSpace E := borel E

local instance instBorelSpaceSmoothing1 : BorelSpace E := ⟨rfl⟩

local instance instOpensMeasurableSpaceSmoothing1 : OpensMeasurableSpace E := by
  infer_instance

variable {K : Set E}

/-- Extend an `L²` function on `K` by zero to a pointwise function on the ambient space. -/
def extendByZeroFun (u : MeasureTheory.Lp ℝ (2 : ℝ≥0∞) (volume.restrict K)) : E → ℝ :=
  K.indicator fun x : E => u x

/-- `extendByZeroFun` packaged as an element of `L²(volume)`. -/
noncomputable def extendByZeroL2 (hKm : MeasurableSet K)
    (u : MeasureTheory.Lp ℝ (2 : ℝ≥0∞) (volume.restrict K)) :
    (E →₂[(volume : Measure E)] ℝ) := by
  classical
  have hu : MeasureTheory.MemLp (fun x : E => u x) (2 : ℝ≥0∞) (volume.restrict K) :=
    MeasureTheory.Lp.memLp u
  have hm :
      MeasureTheory.MemLp (extendByZeroFun (K := K) u) (2 : ℝ≥0∞) (volume : Measure E) := by
    simpa [extendByZeroFun] using
      (MeasureTheory.memLp_indicator_iff_restrict (μ := (volume : Measure E)) (p := (2 : ℝ≥0∞))
          (s := K) (f := fun x : E => u x) hKm).2 hu
  exact hm.toLp (extendByZeroFun (K := K) u)

lemma extendByZeroL2_ae_eq (hKm : MeasurableSet K)
    (u : MeasureTheory.Lp ℝ (2 : ℝ≥0∞) (volume.restrict K)) :
    (extendByZeroL2 (E := E) (K := K) hKm u : E → ℝ) =ᵐ[(volume : Measure E)]
      extendByZeroFun (E := E) (K := K) u := by
  classical
  simp [extendByZeroL2, MeasureTheory.MemLp.coeFn_toLp]

lemma extendByZeroL2_eq_extendByZeroₗᵢ (hKm : MeasurableSet K)
    (u : MeasureTheory.Lp ℝ (2 : ℝ≥0∞) (volume.restrict K)) :
    extendByZeroL2 (E := E) (K := K) hKm u =
      (MeasureTheory.Lp.extendByZeroₗᵢ (μ := (volume : Measure E)) (E := ℝ) (p := (2 : ℝ≥0∞))
        (s := K) hKm) u := by
  classical
  let : Fact (1 ≤ 2) := ⟨by norm_num⟩
  refine MeasureTheory.Lp.ext ?_
  exact (extendByZeroL2_ae_eq   hKm u).trans (show ((MeasureTheory.Lp.extendByZeroₗᵢ (μ := volume) (E := ℝ) (p := 2) (s := K) hKm) u : E → ℝ) =ᵐ[volume] extendByZeroFun (E := E) (K := K) u by
      exact
        MeasureTheory.Lp.extendByZeroₗᵢ_ae_eq (μ := volume) (E := ℝ)
          (p := 2) (s := K) hKm u).symm

lemma norm_extendByZeroL2 (hKm : MeasurableSet K)
    (u : MeasureTheory.Lp ℝ (2 : ℝ≥0∞) (volume.restrict K)) :
    ‖extendByZeroL2 (E := E) (K := K) hKm u‖ = ‖u‖ := by
  classical
  let : Fact (1 ≤ 2) := ⟨by norm_num⟩
  calc
    _ =
        _ := by
          grind [extendByZeroL2_eq_extendByZeroₗᵢ]
    _ = _ :=
      (MeasureTheory.Lp.extendByZeroₗᵢ (μ := volume) (E := ℝ) (p := 2)
        (s := K) hKm).norm_map u

variable (ψ : E → ℝ)

/-- Smoothing by convolution with a fixed kernel `ψ`, applied to the zero-extension from `K`. -/
def smoothFun (u : MeasureTheory.Lp ℝ (2 : ℝ≥0∞) (volume.restrict K)) : E → ℝ :=
  extendByZeroFun (K := K) u ⋆[ContinuousLinearMap.lsmul ℝ ℝ, (volume : Measure E)] ψ

lemma continuous_smoothFun
    (hKm : MeasurableSet K) (hψc : Continuous ψ) (hψcs : HasCompactSupport ψ)
    (u : MeasureTheory.Lp ℝ (2 : ℝ≥0∞) (volume.restrict K)) :
    Continuous (smoothFun (K := K) ψ u) := by
  -- `extendByZeroFun u` is `L²`, hence locally integrable; convolution with a compactly supported
  -- continuous kernel is continuous.
  simpa [smoothFun] using
    hψcs.continuous_convolution_right
      («L» := ContinuousLinearMap.lsmul ℝ ℝ)
      (μ := volume) ((show MeasureTheory.MemLp (extendByZeroFun (K := K) u) 2 volume by
          simpa [extendByZeroFun] using
            (MeasureTheory.memLp_indicator_iff_restrict (μ := volume) (p := 2)
                (s := K) (f := u) hKm).2 (MeasureTheory.Lp.memLp u)).locallyIntegrable (by norm_num)) hψc

lemma support_smoothFun_subset_add_tsupport
    (u : MeasureTheory.Lp ℝ (2 : ℝ≥0∞) (volume.restrict K)) :
    Function.support (smoothFun (E := E) (K := K) ψ u) ⊆ K + tsupport ψ := by
  classical
  have h1 : Function.support (extendByZeroFun (E := E) (K := K) u) ⊆ K := by
    simp [extendByZeroFun]
  exact (show Function.support (smoothFun (E := E) (K := K) ψ u) ⊆ Function.support (extendByZeroFun (E := E) (K := K) u) + Function.support ψ by
      simpa [smoothFun] using
        support_convolution_subset («L» := ContinuousLinearMap.lsmul ℝ ℝ) (μ := volume)
          (f := extendByZeroFun (E := E) (K := K) u) (g := ψ)).trans (add_subset_add h1 (by simpa [tsupport] using (subset_closure : Function.support ψ ⊆ closure (Function.support ψ))))

/-- `smoothFun` packaged as an element of `L²(volume)`. -/
noncomputable def smoothL2 (hK : IsCompact K) (hKm : MeasurableSet K) (hψc : Continuous ψ)
    (hψcs : HasCompactSupport ψ)
    (u : MeasureTheory.Lp ℝ (2 : ℝ≥0∞) (volume.restrict K)) : (E →₂[(volume : Measure E)] ℝ) :=
  let hs : HasCompactSupport (smoothFun (K := K) ψ u) :=
    by
        simpa [smoothFun] using
          ((show HasCompactSupport (extendByZeroFun (K := K) u) by
              classical
              -- The indicator is pointwise supported in `K`.
              simpa [extendByZeroFun] using
                (by
                    refine hK.of_isClosed_subset (isClosed_tsupport _) ?_
                    have : tsupport (K.indicator u) ⊆ closure K := by simpa [tsupport] using closure_mono (Set.support_indicator_subset (s := K) (f := u))
                    simpa [hK.isClosed.closure_eq] using this)).convolution («L» := ContinuousLinearMap.lsmul ℝ ℝ)
            (μ := volume) hψcs)
  let hm : MeasureTheory.MemLp (smoothFun (K := K) ψ u) (2 : ℝ≥0∞) (volume : Measure E) := by
    have hc : Continuous (smoothFun (K := K) ψ u) := continuous_smoothFun (K := K) ψ hKm hψc hψcs u
    exact hc.memLp_of_hasCompactSupport (μ := (volume : Measure E)) hs
  hm.toLp (smoothFun (K := K) ψ u)

lemma smoothL2_ae_eq (hK : IsCompact K) (hKm : MeasurableSet K) (hψc : Continuous ψ)
    (hψcs : HasCompactSupport ψ)
    (u : MeasureTheory.Lp ℝ (2 : ℝ≥0∞) (volume.restrict K)) :
    (smoothL2 (E := E) (K := K) ψ hK hKm hψc hψcs u : E → ℝ) =ᵐ[(volume : Measure E)]
      smoothFun (E := E) (K := K) ψ u := by
  classical
  simp [smoothL2, MeasureTheory.MemLp.coeFn_toLp]
