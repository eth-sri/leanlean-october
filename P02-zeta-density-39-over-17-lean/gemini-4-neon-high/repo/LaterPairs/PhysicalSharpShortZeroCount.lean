module
public import LaterPairs.PhysicalLongMeanCover
public import RetunedShortZeroCount
public import DensityEnergyGM.SharpPolynomialCountWindows

@[expose] public section

open Real Complex Filter MeasureTheory Finset Set
open scoped BigOperators Topology
set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section
namespace Montgomery.RationalMoment.RightDetector.Physical
open MathCollab.Density.Stronger MathCollab.Density GuthMaynard.Improvement

theorem smoothShortZeroCount_of_poly_bound {σ a η Kloss C T₀ : ℝ}
    (hw : PhysicalDetectorWindow σ a) (hη : 0 < η) (hC : 0 < C) (hT₀ : 2 ≤ T₀)
    (hquad : ∀ T t₀ N : ℝ, T₀ ≤ T → T^a ≤ N → N ≤ T^(3*a/2+η) →
      ∀ b : ℕ → ℂ, (∀ n ∈ sourceRatioIndices N, ‖b n‖ ≤ 1) → ∀ W : Finset ℝ,
      (∀ t ∈ W, t ∈ Icc t₀ (t₀+T)) →
      (∀ t ∈ W, ∀ u ∈ W, t ≠ u → 1 ≤ |t-u|) →
      (∀ t ∈ W, N^σ*T^(-2*η) ≤ ‖boundedPolynomial N b t‖) →
      (W.card:ℝ) ≤ C*T^(3*a*(1-σ)+Kloss*η)) (δ : ℝ) :
    ∃ C' : ℝ, 0 < C' ∧ ∀ᶠ T : ℝ in atTop,
      (smoothShortZeroCount η σ a δ T:ℝ) ≤ C'*T^(3*a*(1-σ)+(Kloss+1)*η) := by
  exact smoothShortZeroCount_of_eventually_poly_bound (Kloss := Kloss) hw.sigma_low hη hC δ
    ((smoothPoweredFamily_admissible hw hη δ).mono fun _ h q hq =>
      let ⟨h1,h2,_,h4⟩ := h q hq; ⟨h1,h2,h4⟩)
    (smoothPoweredIndices_card_eventually hw δ)
    ((eventually_ge_atTop T₀).mono fun T hT N t₀ hlo hhi b hb W hW hsep hl =>
      hquad T t₀ N hT hlo hhi b hb W hW hsep hl)

theorem smoothShortZeroCount_sharp_bound {σ a η : ℝ}
    (hw : PhysicalDetectorWindow σ a) (hc : SharpCountWindow σ a) (hη : 0 < η)
    (hηa : η ≤ (1-3*a/2)/2) (δ : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop,
      (smoothShortZeroCount η σ a δ T:ℝ) ≤ C*T^(3*a*(1-σ)+73*η) := by
  obtain ⟨C,hC,hquad⟩ := sharp_polynomial_count_window_loss hc hη hηa
  simpa only [show (72:ℝ)+1 = 73 by norm_num] using
    smoothShortZeroCount_of_poly_bound (Kloss := 72) hw hη hC le_rfl hquad δ

end Montgomery.RationalMoment.RightDetector.Physical
