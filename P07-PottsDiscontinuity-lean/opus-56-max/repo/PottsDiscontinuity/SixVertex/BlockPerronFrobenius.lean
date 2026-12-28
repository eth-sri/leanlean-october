module

public import PottsDiscontinuity.LinearAlgebra.PerronFrobenius
public import PottsDiscontinuity.SixVertex.Irreducible
public import PottsDiscontinuity.SixVertex.TraceFormula

/-!
# Perron–Frobenius eigenvalue of the blocks `V^{[n]}` and the rate of `Z^{(r)}_{6V}`

For `c > 0` and `0 ≤ n ≤ N` the block `V^{[n]}` is symmetric, primitive and has a simple positive
Perron–Frobenius eigenvalue with a strictly positive eigenvector.  With
`Λ_r(N) = pfRoot (V^{[N/2 - r]})` we obtain
`lim_{M → ∞} (1/M) log Z^{(r)}_{6V}(N, M) = log Λ_r(N)` for `N ≥ 1`, `0 ≤ r ≤ N/2`.
-/

@[expose] public section

open Finset Matrix Filter Topology PottsDiscontinuity.PerronFrobenius

namespace PottsDiscontinuity.SixVertex

variable {N : ℕ} {c : ℝ}

/-- `Λ_r(N)`: the Perron–Frobenius eigenvalue (largest eigenvalue) of the block `V^{[N/2 - r]}`. -/
noncomputable def Lambda (c : ℝ) (N r : ℕ) : ℝ := pfRoot (transferBlock N c (N / 2 - r))

/-- Every block `V^{[n]}`, `0 ≤ n ≤ N`, has the Perron–Frobenius property: its largest eigenvalue
is positive and simple, has a strictly positive eigenvector, and every other eigenvalue has
strictly smaller absolute value. -/
theorem transferBlock_perronFrobenius (hc : 0 < c) {n : ℕ} (hn : n ≤ N) :
    0 < pfRoot (transferBlock N c n) ∧
    IsGreatest (spectrum ℝ (transferBlock N c n)) (pfRoot (transferBlock N c n)) ∧
    (∃ v : State N n → ℝ, (∀ x, 0 < v x) ∧
      transferBlock N c n *ᵥ v = pfRoot (transferBlock N c n) • v) ∧
    Module.finrank ℝ (Module.End.eigenspace (Matrix.toLin' (transferBlock N c n))
      (pfRoot (transferBlock N c n))) = 1 ∧
    (transferBlock N c n).charpoly.rootMultiplicity (pfRoot (transferBlock N c n)) = 1 ∧
    ∀ μ ∈ spectrum ℝ (transferBlock N c n), μ ≠ pfRoot (transferBlock N c n) →
      |μ| < pfRoot (transferBlock N c n) := by
  have : Nonempty _ := ⟨packed hn⟩
  grind [perronFrobenius_primitive, transferBlock_isHermitian, transferBlock_isPrimitive]

/-- `Λ_r(N) > 0` for `0 ≤ r ≤ N/2` and `c > 0`. -/
theorem Lambda_pos (hc : 0 < c) {r : ℕ} (hr : r ≤ N / 2) : 0 < Lambda c N r :=
  (transferBlock_perronFrobenius hc  (by omega)).1

/-! ### The one-dimensional blocks `n = 0` and `n = N` -/

end PottsDiscontinuity.SixVertex
