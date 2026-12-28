/-
Copyright (c) 2026 Adam Benenson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam Benenson
-/

module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.FDeriv.Const
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator
public import Mathlib.Topology.Algebra.Support

@[expose] public section

namespace RellichKondrachov.Analysis.FunctionalSpaces.Sobolev.Euclidean

open MeasureTheory

section

variable
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Borel σ-algebra on the model space `E`. -/
local instance instMeasurableSpaceH1 : MeasurableSpace E := borel E

local instance instBorelSpaceH1 : BorelSpace E := ⟨rfl⟩

local instance instOpensMeasurableSpaceH1 : OpensMeasurableSpace E := by infer_instance

variable (μ : Measure E) [IsFiniteMeasureOnCompacts μ]

/-- The space of square-integrable real-valued functions. -/
abbrev L2ℝ  := ↥(E →₂[μ] ℝ)

/-- The space of square-integrable vector-valued functions. -/
abbrev L2E  := ↥(E →₂[μ] E)

/-- The product space containing a function and its first derivative. -/
abbrev H1Target : Type _ := L2ℝ (μ := μ) × L2E (μ := μ)

/-- `C¹` real-valued functions on `E` with compact support, as a submodule of `E → ℝ`. -/
def C1c : Submodule ℝ (E → ℝ) where
  carrier := {f | ContDiff ℝ 1 f ∧ HasCompactSupport f}
  zero_mem' := by
    refine ⟨contDiff_const, ?_⟩
    simpa using (HasCompactSupport.zero : HasCompactSupport (fun _ : E => (0 : ℝ)))
  add_mem' := by
    intro f g hf hg
    refine ⟨hf.1.add hg.1, hf.2.add hg.2⟩
  smul_mem' := by
    intro c f hf
    refine ⟨hf.1.const_smul c, ?_⟩
    -- `HasCompactSupport` is stable under pointwise scalar multiplication.
    exact (HasCompactSupport.smul_left (f := fun _ : E => c) hf.2)

/-- The pointwise gradient (as an `E`-valued function), via Riesz representation. -/
noncomputable def grad (f)  :=
  fun x => (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ f x)

section
variable {f : E → ℝ}

lemma continuous_grad (hf : ContDiff ℝ 1 f) : Continuous (grad (E := E) f) := by
  have : Continuous fun x => (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ f x) :=
    (InnerProductSpace.toDual ℝ E).symm.continuous.comp (hf.continuous_fderiv one_ne_zero)
  exact this

section
variable (hf : f ∈ C1c (E := E))
include hf

omit [CompleteSpace E] in
lemma memLp_of_mem_C1c : MemLp f 2 μ := hf.1.continuous.memLp_of_hasCompactSupport (μ := μ) (p := 2) hf.2

lemma memLp_grad_of_mem_C1c :
    MemLp (grad (E := E) f) 2 μ := (continuous_grad   hf.1).memLp_of_hasCompactSupport (μ := μ) (p := 2) (HasCompactSupport.comp_left (f := fderiv ℝ f) (g := (InnerProductSpace.toDual ℝ E).symm)
          (hf.2.fderiv ℝ) (by simp))

end

end

/-- The `L²` class of a `C¹` compactly supported function. -/
noncomputable def toL2 (f : ↥(C1c (E := E))) : L2ℝ (μ := μ) :=
  (memLp_of_mem_C1c (μ := μ) (E := E) f.2).toLp f.1

/-- The `L²` class of the gradient of a `C¹` compactly supported function. -/
noncomputable def toL2Grad (f : ↥(C1c (E := E))) : L2E (μ := μ) :=
  (memLp_grad_of_mem_C1c (μ := μ) (E := E) f.2).toLp (grad (E := E) f.1)

/-- Linear map sending `C¹_c` functions to their `L²` classes. -/
noncomputable def toL2Linear : ↥(C1c (E := E)) →ₗ[ℝ] L2ℝ (μ := μ) where
  toFun := toL2 (μ := μ) (E := E)
  map_add' := by intro f g
                 apply Lp.ext
                 refine ((memLp_of_mem_C1c (μ := μ) (E := E) (f + g).2).coeFn_toLp).trans ?_
                 filter_upwards [Lp.coeFn_add (toL2 (μ := μ) (E := E) f) (toL2 (μ := μ) (E := E) g), (show (toL2 (μ := μ) (E := E) f) =ᵐ[μ] f.1 from (memLp_of_mem_C1c (μ := μ) (E := E) f.2).coeFn_toLp), (show (toL2 (μ := μ) (E := E) g) =ᵐ[μ] g.1 from (memLp_of_mem_C1c (μ := μ) (E := E) g.2).coeFn_toLp)]
                   with x hxadd hxf hxg
                 calc
                   f.1 x + g.1 x =
                       (toL2 (μ := μ) (E := E) f : E → ℝ) x +
                         (toL2 (μ := μ) (E := E) g : E → ℝ) x := by
                     simp [hxf, hxg]
                   _ = _ := by
                     simpa [Pi.add_apply] using hxadd.symm
  map_smul' := by intro c f
                  apply Lp.ext
                  refine ((memLp_of_mem_C1c (μ := μ) (E := E) (c • f).2).coeFn_toLp).trans ?_
                  filter_upwards [Lp.coeFn_smul c (toL2 (μ := μ) (E := E) f), (show (toL2 (μ := μ) (E := E) f) =ᵐ[μ] f.1 from (memLp_of_mem_C1c (μ := μ) (E := E) f.2).coeFn_toLp)] with x hxsmul hxf
                  simp [Pi.smul_apply, hxsmul, hxf]

/-- Linear map sending `C¹_c` functions to the `L²` class of their gradient. -/
noncomputable def toL2GradLinear : ↥(C1c (E := E)) →ₗ[ℝ] L2E (μ := μ) where
  toFun := toL2Grad (μ := μ) (E := E)
  map_add' := by intro f g
                 apply Lp.ext
                 refine ((memLp_grad_of_mem_C1c (μ := μ) (E := E) (f + g).2).coeFn_toLp).trans ?_
                 filter_upwards [Lp.coeFn_add (toL2Grad (μ := μ) (E := E) f) (toL2Grad (μ := μ) (E := E) g), (show (toL2Grad (μ := μ) (E := E) f) =ᵐ[μ] grad (E := E) f.1 from (memLp_grad_of_mem_C1c (μ := μ) (E := E) f.2).coeFn_toLp),
                   (show (toL2Grad (μ := μ) (E := E) g) =ᵐ[μ] grad (E := E) g.1 from (memLp_grad_of_mem_C1c (μ := μ) (E := E) g.2).coeFn_toLp)] with x hxadd hxf hxg
                 have hgrad :
                     grad (E := E) (f.1 + g.1) x = grad (E := E) f.1 x + grad (E := E) g.1 x := by
                   simp [grad, fderiv_add ((f.2.1.differentiable one_ne_zero).differentiableAt) ((g.2.1.differentiable one_ne_zero).differentiableAt), map_add]
                 calc
                   grad (E := E) (f.1 + g.1) x = grad (E := E) f.1 x + grad (E := E) g.1 x := hgrad
                   _ =
                       (toL2Grad (μ := μ) (E := E) f) x +
                         (toL2Grad (μ := μ) (E := E) g) x := by
                       simp [hxf, hxg]
                   _ = _ := by
                       simpa [Pi.add_apply] using hxadd.symm
  map_smul' := by intro c f
                  apply Lp.ext
                  refine ((memLp_grad_of_mem_C1c (μ := μ) (E := E) (c • f).2).coeFn_toLp).trans ?_
                  filter_upwards [Lp.coeFn_smul c (toL2Grad (μ := μ) (E := E) f), (show (toL2Grad (μ := μ) (E := E) f) =ᵐ[μ] grad (E := E) f.1 from (memLp_grad_of_mem_C1c (μ := μ) (E := E) f.2).coeFn_toLp)] with x hxsmul hxf
                  calc
                    _ = _ := (show grad (E := E) (c • f.1) x = c • grad (E := E) f.1 x by simp [grad, fderiv_const_smul ((f.2.1.differentiable one_ne_zero).differentiableAt), map_smul])
                    _ = c • (toL2Grad (μ := μ) (E := E) f) x := by
                      simp [hxf]
                    _ = _ := by
                      -- `Lp.coeFn_smul` gives the pointwise evaluation of `c • f` in `L²`.
                      simpa [Pi.smul_apply] using hxsmul.symm

/-- The graph map `f ↦ (f, ∇f)` into `L² × L²(E)`. -/
noncomputable def graph : ↥(C1c (E := E)) →ₗ[ℝ] H1Target (μ := μ) :=
  (toL2Linear (μ := μ) (E := E)).prod (toL2GradLinear (μ := μ) (E := E))

/-- The Euclidean `H¹` space (as a closed submodule of `L² × L²(E)`). -/
noncomputable def h1 : Submodule ℝ (H1Target (μ := μ)) :=
  (LinearMap.range (graph (μ := μ) (E := E))).topologicalClosure

/-- The continuous embedding `H¹ → L²`. -/
noncomputable def h1ToL2 : ↥(h1 (μ := μ) (E := E)) →L[ℝ] L2ℝ (μ := μ) :=
  (ContinuousLinearMap.fst ℝ (L2ℝ (μ := μ)) (L2E (μ := μ))).comp
    (Submodule.subtypeL (h1 (μ := μ) (E := E)))

/-- The continuous gradient map `H¹ → L²(E)`. -/
noncomputable def h1ToL2Grad : ↥(h1 (μ := μ) (E := E)) →L[ℝ] L2E (μ := μ) :=
  (ContinuousLinearMap.snd ℝ (L2ℝ (μ := μ)) (L2E (μ := μ))).comp
    (Submodule.subtypeL (h1 (μ := μ) (E := E)))
