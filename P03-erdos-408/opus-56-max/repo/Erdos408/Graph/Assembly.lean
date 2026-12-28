module

public import Erdos408.Graph.Comparison
public import Erdos408.Graph.Pairing

/-!
# The expanded family

From an upstream family in residual form, with raw pattern `raw` and blocks
`block`, the comparison patterns of `GraphTransference` are the terms of its
other patterns (`famIndex`, enumerated by `famPoint`). Upstream's pairing of
endpoints of the position alone is the raw pattern pairing plus the term
pairings (`pairing_eq_family`), and the term weights sum to at most
`ξ⁻² Q⁴` times the pattern mass (`sum_norm_termWeight_family_le`).
-/

@[expose] public section

namespace Erdos408.Graph

open Erdos821.Blueprint.Graph

open Erdos821.Blueprint.Analytic (CharacterIndex)

variable {G : PrimeGroups} {J m : ℕ}
  {q₀ c₀ C₀ vlo vhi : ℝ} {hq₀ : 0 < q₀} {hq₁ : q₀ < 1} {hc₀ : 0 < c₀} {hvlo : 0 < vlo}

section

variable (B : Family (fixedData q₀ c₀ C₀ vlo vhi hq₀ hq₁ hc₀ hvlo) G J m) (raw : Fin B.count)
  (block : G.BigGroup → Bool) (Q : ℕ) (h ξ : ℝ)

/-- The terms of all comparison patterns. -/
noncomputable def famIndex  :=
  (Finset.univ.erase raw).sigma fun v => terms (B.pattern v) block Q h ξ

/-- The `ν`-th term of the comparison patterns. -/
noncomputable def famPoint (ν)  :=
  ((famIndex B raw block Q h ξ).equivFin.symm ν).val

/-- Summing over the enumerated terms is summing over the comparison patterns
and their terms. -/
lemma sum_famPoint {R } [AddCommMonoid R]
    (Φ : (Σ _, ℤ × CharacterIndex Q × ℤ × CharacterIndex Q) → R) :
    ∑ ν, Φ (famPoint B raw block Q h ξ ν) =
      ∑ v ∈ Finset.univ.erase raw, ∑ τ ∈ terms (B.pattern v) block Q h ξ, Φ ⟨v, τ⟩ := by
  unfold famPoint
  rw [Equiv.sum_comp (famIndex B raw block Q h ξ).equivFin.symm fun σ => Φ σ.val,
    Finset.sum_coe_sort (famIndex B raw block Q h ξ) Φ, famIndex, Finset.sum_sigma]
