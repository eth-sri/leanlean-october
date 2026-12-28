/-
Copyright (c) 2026 Adam Benenson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam Benenson
-/

module

public import RellichKondrachov.Analysis.FunctionalSpaces.Sobolev.Euclidean.TranslationEstimateL2
public import Mathlib.Topology.Order.OrderClosed

@[expose] public section

namespace RellichKondrachov.Analysis.FunctionalSpaces.Sobolev.Euclidean

open MeasureTheory Set

noncomputable section

section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Borel σ-algebra on the model space `E`. -/
local instance instMeasurableSpaceTranslationEstimateH1 :
    MeasurableSpace E := borel E

variable (μ : Measure E) [μ.IsAddRightInvariant] [IsFiniteMeasureOnCompacts μ] [SFinite μ]

/-- `H¹` translation estimate via closure: `‖τ_a u - u‖₂ ≤ ‖a‖ · ‖∇u‖₂`. -/
theorem norm_translateL2_sub_h1ToL2_le (a : E) (u : ↥(h1 (μ := μ) (E := E))) :
    ‖translateL2 (μ := μ) (F := ℝ) a (h1ToL2 (μ := μ) (E := E) u) -
        h1ToL2 (μ := μ) (E := E) u‖ ≤
      ‖a‖ * ‖h1ToL2Grad (μ := μ) (E := E) u‖ := by
  classical
  -- Work in the ambient space `L² × L²(E)`.
  let V : Type _ := (E →₂[μ] ℝ) × (E →₂[μ] E)
  let S : Set V :=
    {v |
      ‖translateL2 (μ := μ) (F := ℝ) a v.1 - v.1‖ ≤
        ‖a‖ * ‖v.2‖}
  simpa [S, V, h1ToL2, h1ToL2Grad] using (closure_minimal (by
          rintro v ⟨f, rfl⟩
          simpa [S, graph, toL2Linear, toL2GradLinear] using
            norm_translateL2_sub_toL2_le (μ := μ) (E := E) a f) (show IsClosed S from isClosed_le (by
                      have hfst : Continuous fun v : V => v.1 := continuous_fst
                      exact continuous_norm.comp (by exact ((translateL2 (μ := μ) (F := ℝ) a).toContinuousLinearMap.continuous.comp hfst).sub hfst)) (by fun_prop))) (show (u : V) ∈ closure (LinearMap.range (graph (μ := μ) (E := E)) : Set V) by
                have hu1 := show (u : V) ∈ ((LinearMap.range (graph (μ := μ) (E := E))).topologicalClosure : Set V) by
                            have hu0 : (u : V) ∈ h1 (μ := μ) (E := E) := u.2
                            dsimp [h1] at hu0
                            exact hu0
                rw [Submodule.topologicalClosure_coe] at hu1
                exact hu1)
