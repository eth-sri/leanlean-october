module

public import OAI.NumberTheory.DirichletL.Moments.DivisorSlots

public section

namespace OAI.SevenEighths.CenteredMomentDivisorBoundary

local notation "O" => ActualEisensteinCubic.O

theorem divisor_dyad_card (Ds : Finset (Ideal O)) (T : ℝ) (hT : 1 ≤ T)
    (hD : ∀ D ∈ Ds,D ≠ 0) (hN : ∀ D ∈ Ds,(Ideal.absNorm D:ℝ) < 2*T) :
    (Ds.card:ℝ) ≤ 256*T := by
  linarith [DescentFiberCost.finite_ideal_count_real Ds (2*T) (by linarith) hD (fun D hD => (hN D hD).le)]
