module

public import OAI.NumberTheory.DirichletL.Reflection.CanonicalChoiceEnergy
public import OAI.NumberTheory.DirichletL.Reflection.InactiveSource

public section

namespace OAI.SevenEighths.InverseReflectedPhase

open ActualEisensteinCubic CubicEisenstein

open scoped Classical

noncomputable section

universe v

lemma inactiveRows_mem {σ φ } [Fintype σ] [DecidableEq σ]
    (rows : Finset (Ideal Eis)) (lists : σ→Finset (Ideal Eis)) (T : Finset σ)
    (FF : φ→Ideal Eis) (b : ∀ i,lists i.val) (K : Ideal Eis) :
    K∈inactiveRowSet rows lists T FF b ↔ K∈rows ∧
      IsCoprime K (∏ i : {i // i∉T},(b i).val) ∧ ∀ j i,(b i).val≠FF j := Finset.mem_filter
