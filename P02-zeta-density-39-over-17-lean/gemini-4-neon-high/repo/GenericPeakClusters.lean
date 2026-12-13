module
public import GenericMeanCounting
public import MathCollab.Density.Stronger.PointMean.PeaksInput

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset MeasureTheory
namespace Montgomery.CriticalPeak
open MathCollab.Density MathCollab.Density.Stronger MathCollab.Density.Stronger.Peaks

theorem exists_pointCluster_superlevel_count
    {a g b : ℝ} (hCount : LocalMeanCount a g b)
    {δ κ ν : ℝ} (hδ : 0 < δ) (hκ : 0 < κ) (hν : 0 < ν) :
    ∃ P C D H₀ : ℝ, 0 < P ∧ 0 < C ∧ 0 < D ∧ 40000 ≤ H₀ ∧
      ∀ (H G V : ℝ) (W : Finset ℝ) (m : ℕ),
        H₀ ≤ H → 0 < G → G ≤ H → 0 < V →
        2*(Real.log (3*H))^2 ≤ G →
        (∀ t : ℝ, H ≤ t → t ≤ 2*H →
          t^δ ≤ G ∧ G ≤ t^(1/2-δ) ∧ t^(1/4+κ) ≤ G) →
        2*P*Real.log (3*H) ≤ V^2 →
        C*G*Real.log (3*H) ≤ V^2/(16*P*Real.log (3*H)) →
        oneSeparated W →
        (∀ t ∈ W, H ≤ t ∧ t ≤ 2*H) →
        (∀ t ∈ W, V ≤ zetaMomentCriticalNorm t) → 0 < m →
        ((pointClusterSuperlevel H G W m).card:ℝ) ≤
          2*D*H^ν*
            (H/(G*((m:ℝ)*(V^2/(16*P*Real.log (3*H))))^2) +
              H^a/(G^g*((m:ℝ)*(V^2/(16*P*Real.log (3*H))))^b)) :=
  exists_pointCluster_superlevel_count_general PointMean.pointMeanInput_native hCount hδ hκ hν

theorem occupancy_inverse_power_budget {a g b H G A m : ℝ}
    (hH : 0 < H) (hG : 0 < G) (hA : 0 < A) (hm : 1 ≤ m) (hb : 2 ≤ b) :
    H/(G*(m*A)^2)+H^a/(G^g*(m*A)^b) ≤
      (H/(G*A^2)+H^a/(G^g*A^b))/m^2 :=
  occupancy_inverse_power_budget_general hH hG hA hm hb

theorem exists_pointValue_card_le_with_width
    {a g b : ℝ} (hb : 2 ≤ b) (hCount : LocalMeanCount a g b)
    {δ κ ν : ℝ} (hδ : 0 < δ) (hκ : 0 < κ) (hν : 0 < ν) :
    ∃ P C D H₀ : ℝ, 0 < P ∧ 0 < C ∧ 0 < D ∧ 40000 ≤ H₀ ∧
      ∀ (H G V : ℝ) (W : Finset ℝ),
        H₀ ≤ H → 0 < G → G ≤ H → 0 < V →
        2*(Real.log (3*H))^2 ≤ G →
        (∀ t : ℝ, H ≤ t → t ≤ 2*H →
          t^δ ≤ G ∧ G ≤ t^(1/2-δ) ∧ t^(1/4+κ) ≤ G) →
        2*P*Real.log (3*H) ≤ V^2 →
        C*G*Real.log (3*H) ≤ V^2/(16*P*Real.log (3*H)) →
        oneSeparated W →
        (∀ t ∈ W, H ≤ t ∧ t ≤ 2*H) →
        (∀ t ∈ W, V ≤ zetaMomentCriticalNorm t) →
        (W.card:ℝ) ≤ D*H^ν*
          (H/(G*(V^2/(16*P*Real.log (3*H)))^2) +
            H^a/(G^g*(V^2/(16*P*Real.log (3*H)))^b)) :=
  exists_pointValue_card_le_with_width_general hb PointMean.pointMeanInput_native hCount hδ hκ hν

end Montgomery.CriticalPeak
