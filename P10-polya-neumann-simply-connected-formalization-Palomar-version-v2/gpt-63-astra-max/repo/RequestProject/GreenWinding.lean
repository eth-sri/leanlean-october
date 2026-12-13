module

public import Mathlib.Analysis.Complex.MeanValue
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import RequestProject.ArcLength

@[expose] public section

open MeasureTheory Set Filter Metric
open scoped ComplexConjugate Real Topology

noncomputable section

namespace PolyaNeumann

/-- A Lipschitz curve has planar measure zero. -/
theorem volume_image_Icc_eq_zero {γ : ℝ → ℂ} {K : NNReal} (hK : LipschitzWith K γ) (a b : ℝ) :
    volume (γ '' Icc a b) = 0 := by
  set g : ℝ → ℝ × ℝ := Complex.equivRealProdCLM ∘ γ
  have hg : LipschitzWith (‖(Complex.equivRealProdCLM : ℂ →L[ℝ] ℝ × ℝ)‖₊ * K) g :=
    (Complex.equivRealProdCLM : ℂ →L[ℝ] ℝ × ℝ).lipschitzWith.comp hK
  have hd : dimH (g '' Icc a b) < ((2 : NNReal) : ENNReal) := by
    calc dimH (g '' Icc a b) ≤ dimH (Icc a b) := hg.dimH_image_le _
      _ ≤ dimH (univ : Set ℝ) := dimH_mono (subset_univ _)
      _ = 1 := by rw [Real.dimH_univ_eq_finrank]; simp
      _ < _ := by norm_num
  rw [← preimage_image_eq (γ '' Icc a b) Complex.measurableEquivRealProd.injective,
    Complex.volume_preserving_equiv_real_prod.measure_preimage_equiv,image_image]
  have h := hausdorffMeasure_of_dimH_lt hd
  rw [NNReal.coe_ofNat,MeasureTheory.hausdorffMeasure_prod_real] at h
  exact h

end PolyaNeumann
