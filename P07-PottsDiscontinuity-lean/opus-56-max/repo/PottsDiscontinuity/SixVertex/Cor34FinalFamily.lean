module

public import Mathlib
public import PottsDiscontinuity.SixVertex.Cor34FinalNormalization
public import PottsDiscontinuity.SixVertex.Cor34FinalWave

/-! # Corollary 3.4: discharge the conditional Bethe branch premise -/

@[expose] public section

open Filter Topology
open Matrix
open PottsDiscontinuity.PerronFrobenius

namespace PottsDiscontinuity.SixVertex

/-- The even Theorem 2.3 family satisfies the normalized block eigenvector premise of
`cor34_even_bethe_branch_eventually_physical_pfRoot` (the Bethe side of Corollary 3.4) and hence
agrees eventually with the physical Perron root. -/
theorem cor34_final_even_family_eventually_physical_pfRoot {N n r : ℕ}
    {d₀ : ℝ} {p P : ℝ → Fin n → ℝ}
    (hd₀ : d₀ < -1) (hp : ∀ d ≤ d₀, p d ∈ Bethe.S_n n)
    (hBE : ∀ d ≤ d₀, Bethe.DiscreteBetheEquation d N n (p d))
    (hformula : ∀ d ≤ d₀, p d = P (1 / d))
    (hPanalytic : AnalyticAt ℝ P 0)
    (hP0 : P 0 = Bethe.discreteBaseSolution N n)
    (hNpos : 0 < N) (hbound : 2 * n ≤ N) (hnpos : 0 < n)
    (hn : Even n) (hN : N = 2 * (n + r)) (hr : 0 ≤ r) :
    ∀ᶠ ε in 𝓝[<] 0,
      BetheAnsatz.eigenvalueRegular (Real.sqrt (2 - 2 / ε)) (P ε) =
        (pfRoot (transferBlock N (Real.sqrt (2 - 2 / ε)) n)) := by
  have hPcont  := hPanalytic.continuousAt
  have hInv : ∀ᶠ ε in 𝓝[<] 0, 1 / ε ≤ d₀ := by
    simpa  using tendsto_inv_nhdsLT_zero.eventually (Iic_mem_atBot d₀)
  have hEig : ∀ᶠ ε in 𝓝[<] 0,
      cor34_normalizedBlockWave (N := N) ε (P ε) ≠ 0 ∧
        (cor34_normalizedTransferBlock N n ε).map (algebraMap ℝ ℂ) *ᵥ
            cor34_normalizedBlockWave  ε (P ε) =
          cor34_normalizedRegularEigenvalue ε (P ε) •
            cor34_normalizedBlockWave  ε (P ε) := by
    filter_upwards [(cor34_final_eventually_normalizedBlockWave_ne_zero
        hPcont hP0 hNpos hbound), hInv, self_mem_nhdsWithin] with ε hw hΔ hε
    grind [cor34_final_even_normalized_eigen]
  grind [cor34_even_bethe_branch_eventually_physical_pfRoot]

end PottsDiscontinuity.SixVertex
