module
public import PeakWidthPowers
public import MathCollab.Density.Stronger.Peaks.WidthRanges

@[expose] public section
open Filter Finset
open MathCollab.Density MathCollab.Density.Stronger MathCollab.Density.Stronger.Peaks
set_option autoImplicit false
noncomputable section
namespace Montgomery.CriticalPeak

theorem exists_pointValue_card_le_source_range
    {a g b : ℝ} (hb : 2 ≤ b) (hCount : LocalMeanCount a g b)
    {δ κ ν : ℝ} (hδ : 0 < δ) (hδUpper : δ ≤ 1/4)
    (hκ : 0 < κ) (hν : 0 < ν) :
    ∃ K D H₀ : ℝ, 0 < K ∧ 0 < D ∧ 40000 ≤ H₀ ∧
      ∀ (H V : ℝ) (W : Finset ℝ),
        H₀ ≤ H → 0 < V →
        K*(Real.log (3*H))^2*(2*H)^(1/4+κ) ≤ V^2 →
        V^2 ≤ K*(Real.log (3*H))^2*H^(1/2-δ) →
        oneSeparated W →
        (∀ t ∈ W, H ≤ t ∧ t ≤ 2*H) →
        (∀ t ∈ W, V ≤ zetaMomentCriticalNorm t) →
        (W.card:ℝ) ≤ D*H^ν*
          (H*(Real.log (3*H))^4/V^6 + H^a*(Real.log (3*H))^(2*g+b)/V^(2*g+2*b)) :=
  exists_pointValue_card_le_source_range_general hδ hδUpper hκ
    (exists_pointValue_card_le_with_width hb hCount hδ hκ hν)

end Montgomery.CriticalPeak
