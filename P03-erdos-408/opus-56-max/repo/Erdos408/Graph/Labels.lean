module

public import Erdos408.Graph.Encoding

/-!
# Subtype labels against `ℕ`-valued lists

Upstream labels are functions `g ↦ Fin M → {p // p ∈ P g}`, and its auxiliary
labels fill every one of the first `J` slots. `GraphTransference` uses
`ℕ`-valued lists, and auxiliary labels only in the free slots `C g`, with `1`
elsewhere. Summing over upstream labels is summing over their values
(`sum_vals`). Summing over upstream auxiliary labels against their mass
`∏ μ_g` integrates out the slots outside `C g`, since `∑_p μ_g(p) = 1`
(`sum_trim`).
-/

@[expose] public section

namespace Erdos408.Graph

open Erdos821.Blueprint.Graph

variable {G : PrimeGroups}

/-- The values of upstream labels, as `ℕ`-valued lists. -/
def vals {M } (a : G.Labels M) : Fin G.count → Fin M → ℕ :=
  fun g i => (a g i).val

/-- Upstream auxiliary labels trimmed to the slots `C g`: their values there,
and `1` elsewhere. -/
def trim {J } (C : Fin G.count → Finset (Fin J)) (u : G.Aux J)  :=
  fun g i => if i ∈ C g then (u g i).val else 1

/-- Upstream's group mass is the harmonic mass. -/
lemma V_eq_harmonicMass (g) : G.V g = harmonicMass (G.primes g) := by
  simp [PrimeGroups.V, harmonicMass]

/-- Summing over upstream labels is summing over their values. -/
lemma sum_vals {M } {R } [AddCommMonoid R] (Φ : (Fin G.count → Fin M → ℕ) → R) :
    ∑ a : G.Labels M, Φ (vals a) =
      ∑ p ∈ Fintype.piFinset (fun g => Fintype.piFinset fun _ : Fin M => G.primes g), Φ p := by
  refine Finset.sum_bij' (fun a _ => vals a)
    (fun p hp g i => ⟨p g i, Fintype.mem_piFinset.mp (Fintype.mem_piFinset.mp hp g) i⟩)
    (fun a _ => ?_) (fun _ _ => Finset.mem_univ _) (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl)
  simp only [Fintype.mem_piFinset]
  exact fun g i => (a g i).property
