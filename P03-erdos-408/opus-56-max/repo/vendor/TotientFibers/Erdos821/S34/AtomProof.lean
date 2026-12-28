module

public import Erdos821.S34.OwnedLeafProofs
public import Erdos821.S34.AtomBound

public section

open Filter

namespace Erdos821.Blueprint.Analytic

theorem product_atom_bound_proof : Erdos821.Blueprint.Analytic.product_atom_bound_statement := by
  intro P m
  filter_upwards [eventually_ge_atTop (Real.exp 1)] with x hx
  intro G hG k hk n hn
  have hc := Erdos821.S34Core.product_atom_group_count
    (Erdos821.S34Core.coreGroups G) k m G.big P.vmin P.positive.2.2.1 (by
        intro g _
        exact (hG.2.2.1 g).1) (fun g => (hk.2 g).1) (show ∀ g, g ∉ G.big → k g = 0 by
        intro g hg
        have hsmall : g ∈ G.small := by simpa only [PrimeGroups.big, Finset.mem_sdiff,
          Finset.mem_univ, true_and, not_not] using hg
        exact (hk.2 g).2 hsmall) n
  exact hc.trans (div_le_div_of_nonneg_right (Erdos821.S34Core.group_cost_log_power m G.big.card P.vmin P.C₀ (L x)
        (by
            rw [L, ← Real.log_exp 1]
            gcongr) hG.2.1.2) (Nat.cast_nonneg n))
