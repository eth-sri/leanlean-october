module

public import PottsDiscontinuity.Bethe.Theorem23
public import PottsDiscontinuity.SixVertex.Cor34Final

/-! # Corollary 3.4 at the endpoint, for an even number of roots -/

@[expose] public section

open PottsDiscontinuity.PerronFrobenius

namespace PottsDiscontinuity.SixVertex

/-- Theorem 2.3 supplies a density-controlled Bethe state at `Δ₀`; Corollary 3.4 identifies its
Bethe eigenvalue with the `r`-sector Perron root. -/
theorem cor34_final_exists_family_at_endpoint (r : ℕ) {d₀ : ℝ} (hd₀ : d₀ < -1) :
    ∃ K : ℝ, 0 < K ∧ ∃ N₀ : ℕ, 0 < N₀ ∧ ∀ N : ℕ, N₀ ≤ N → Even N → Even (N / 2 - r) →
      ∃ hn : 0 < N / 2 - r, ∃ hs : 2 * (N / 2 - r) ≤ N, ∃ p, ∃ hp : p ∈ Bethe.S_n (N / 2 - r),
        Bethe.DiscreteBetheEquation d₀ N _ p ∧
        Bethe.densityNorm d₀ hd₀ (fun x => Bethe.rootStepDensity N _ p hp hn hs x - Bethe.rho d₀ x)
          (Bethe.rootStepDensity_error_bddAbove hd₀ _ hp hn hs) ≤ K / N ∧
        (Lambda (√(2 - 2 * d₀)) N r : ℂ) = BetheAnsatz.eigenvalueRegular (√(2 - 2 * d₀)) p := by
  obtain ⟨K, hK, N₀, hN₀, d₁, hd₀₁, hd₁, h⟩ := Bethe.theorem23 r hd₀
  refine ⟨K, hK, N₀, hN₀, fun N hN hN' hn' => ?_⟩
  obtain ⟨hn, hs, p, hp, hBE, hpA, ⟨P, hPA, hP0, hP⟩, hD⟩ := h N hN hN'
  exact ⟨hn, hs, p d₀, hp d₀ le_rfl, hBE d₀ le_rfl, hD d₀ le_rfl, cor34_final_even_all_parameters hd₀ hd₀₁ hd₁ hpA hp hBE hP
    hPA hP0 (by omega) hs hn hn' (by obtain ⟨m, rfl⟩ := hN'; omega) (Nat.zero_le r) d₀ le_rfl⟩

end PottsDiscontinuity.SixVertex
