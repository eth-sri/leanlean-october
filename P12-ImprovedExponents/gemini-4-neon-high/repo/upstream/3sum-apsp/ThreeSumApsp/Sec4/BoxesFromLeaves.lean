/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import ThreeSumApsp.Sec4.Lemma27_28

@[expose] public section

open Finset

namespace ThreeSumApsp

variable {L m t : ℕ} {η : OutStr L} {τ : Leaf L}

def starBelow (η : OutStr L) (τ : Leaf L) : Cube L :=
  Cube.starAt (FV (innerSetO η) (Zof (innerSetO η) τ)) τ

theorem boxOfLeaf_eq_starBelow (hτ : Leaf.Contributes τ η) (hord : order m τ = t) :
    boxOfLeaf m t η τ = starBelow η τ := by
  have hz : (Zof (innerSetO η) τ).card = m - t := by have := order_eq_sub_card_Zof m η τ hτ; omega
  simp [boxOfLeaf, starBelow, Vof, lowest, hz]

theorem starBelow_mem (hτ : Leaf.Contributes τ η) (hord : order m τ = t) :
    starBelow η τ ∈ (Vsets m t η).biUnion (BV η) := by
  have hz : (Zof (innerSetO η) τ).card = m - t := by have := order_eq_sub_card_Zof m η τ hτ; omega
  have hmem := boxOfLeaf_mem_BV m t hτ
  rw [boxOfLeaf_eq_starBelow hτ hord, show Vof m t (innerSetO η) (Zof (innerSetO η) τ) = Zof (innerSetO η) τ by
    simp [Vof, lowest, hz]] at hmem
  exact mem_biUnion.2 ⟨_, mem_powersetCard.2 ⟨filter_subset _ _, hz⟩, hmem⟩

end ThreeSumApsp
