module

public import Erdos821.S2High.LocalEstimates

public section

namespace Erdos821.S2High

open Erdos821.Blueprint.Graph

theorem baselinePrime_eq_sum_div (F) (n p) :
    baselinePrime F n p = 1 - (∑ i : Fin (n + 1), eta F n i) / p := by
  unfold baselinePrime
  congr 1
  ring
