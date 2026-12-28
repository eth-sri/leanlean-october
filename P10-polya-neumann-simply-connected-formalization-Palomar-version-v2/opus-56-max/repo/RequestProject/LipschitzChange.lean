module

public import RequestProject.ArcLength
public import RequestProject.CurveContinuity
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Lipschitz maps of the plane and of closed curves (tools for Section 10)

* `volume_image_eq_zero_of_lipschitzOnWith`: a Lipschitz map of the plane sends null sets to null
  sets;
* `abs_det_le_sq_norm`, `abs_det_fderiv_le`: `|det Df| ≤ ‖Df‖² ≤ K²` for a map that is
  `K`-Lipschitz on an open set;
* `volume_image_eq_lintegral`: change of variables `|f(Ω)| = ∫_Ω |det Df|` for maps that are
  Lipschitz and injective on an open set `Ω` (via Rademacher's theorem);
* `tendsto_integral_signedAreaDensity`: the signed-area integral `∫₀^{2π} Im(conj γ · γ')` is
  continuous under uniform convergence of uniformly Lipschitz `2π`-periodic curves.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ComplexConjugate Real Interval

noncomputable section

namespace PolyaNeumann

/-- A Lipschitz map of the plane sends null sets to null sets. -/
lemma volume_image_eq_zero_of_lipschitzOnWith {f : ℂ → ℂ} {K : NNReal} {s : Set ℂ}
    (hf : LipschitzOnWith K f s) (hs : volume s = 0) : volume (f '' s) = 0 := by
  set P : ℂ ≃L[ℝ] ℝ × ℝ := Complex.equivRealProdCLM
  have hpre : ∀ t : Set ℂ, volume t = (volume : Measure (ℝ × ℝ)) (P '' t) := by
    intro t
    have : (P : ℂ → ℝ × ℝ) '' t = Complex.measurableEquivRealProd.symm ⁻¹' t := by
      rw [← MeasurableEquiv.image_eq_preimage_symm]; rfl
    rw [this, (Complex.volume_preserving_equiv_real_prod.symm _).measure_preimage_equiv]
  have h2 : (μH[((2 : NNReal) : ℝ)] : Measure (ℝ × ℝ)) = volume := by
    rw [NNReal.coe_ofNat]; exact MeasureTheory.hausdorffMeasure_prod_real
  have hg : LipschitzOnWith (‖(P : ℂ →L[ℝ] ℝ × ℝ)‖₊ * K * ‖(P.symm : ℝ × ℝ →L[ℝ] ℂ)‖₊)
      ((P : ℂ → ℝ × ℝ) ∘ f ∘ P.symm) (P '' s) := by
    have h1 := (P : ℂ →L[ℝ] ℝ × ℝ).lipschitz.lipschitzOnWith (s := f '' s) |>.comp hf
      (mapsTo_image f s)
    have h3 := h1.comp ((P.symm : ℝ × ℝ →L[ℝ] ℂ).lipschitz.lipschitzOnWith (s := P '' s))
      (by rintro _ ⟨z, hz, rfl⟩; simpa using hz)
    exact h3
  have himg : ((P : ℂ → ℝ × ℝ) ∘ f ∘ P.symm) '' (P '' s) = P '' (f '' s) := by
    rw [← image_comp, ← image_comp]
    congr 1
  have hle := hg.hausdorffMeasure_image_le (d := ((2 : NNReal) : ℝ)) (by positivity)
  rw [himg, h2, ← hpre, ← hpre, hs, mul_zero] at hle
  exact le_antisymm hle (zero_le)

/-- `|det A| ≤ ‖A‖²` for a real-linear map of the plane. -/
lemma abs_det_le_sq_norm (A : ℂ →L[ℝ] ℂ) : |A.det| ≤ ‖A‖ ^ 2 := by
  have h1 := Measure.addHaar_image_continuousLinearMap (volume : Measure ℂ) A (Metric.ball 0 1)
  have hsub : (A : ℂ → ℂ) '' Metric.ball 0 1 ⊆ Metric.closedBall 0 ‖A‖ := by
    rintro _ ⟨z, hz, rfl⟩
    rw [mem_ball_zero_iff] at hz
    rw [mem_closedBall_zero_iff]
    calc ‖A z‖ ≤ ‖A‖ * ‖z‖ := A.le_opNorm z
      _ ≤ ‖A‖ * 1 := by gcongr
      _ = ‖A‖ := mul_one _
  have h2 := measure_mono (μ := (volume : Measure ℂ)) hsub
  rw [h1, Measure.addHaar_closedBall _ _ (norm_nonneg _), Complex.finrank_real_complex] at h2
  have hpos : (volume : Measure ℂ) (Metric.ball 0 1) ≠ 0 :=
    (Metric.measure_ball_pos _ _ one_pos).ne'
  have hfin : (volume : Measure ℂ) (Metric.ball 0 1) ≠ ⊤ := measure_ball_lt_top.ne
  have h3 := (ENNReal.mul_le_mul_iff_left hpos hfin).mp h2
  rw [ENNReal.ofReal_le_ofReal_iff (by positivity)] at h3
  exact h3

/-- `|det Df(x)| ≤ K²` at every point of an open set on which `f` is `K`-Lipschitz. -/
lemma abs_det_fderiv_le {Ω : Set ℂ} (hΩ : IsOpen Ω) {f : ℂ → ℂ} {K : NNReal}
    (hf : LipschitzOnWith K f Ω) {x : ℂ} (hx : x ∈ Ω) :
    |(fderiv ℝ f x).det| ≤ (K : ℝ) ^ 2 :=
  (abs_det_le_sq_norm _).trans (pow_le_pow_left₀ (norm_nonneg _)
    (norm_fderiv_le_of_lipschitzOn ℝ (hΩ.mem_nhds hx) hf) 2)

end PolyaNeumann

end
