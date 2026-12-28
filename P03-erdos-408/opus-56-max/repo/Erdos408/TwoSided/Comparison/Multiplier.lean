module

public import Erdos408.TwoSided.Setup
public import Erdos821.P5Minor.MinorArcTask
public import Erdos821.S34.OwnedLeafProofs

/-!
# The bilinear multiplier and the minor arcs

S6–S7 of `blueprint/two_sided_correlation.md` §5.2 (PD (6.20)–(6.21), WD §5.3). The
multiplier `𝔪(θ) = 𝔼_a b₁(D_A) b₂(D_B) e(θ D_A D_B)` is bilinear in independent free products,
`𝔪(θ) = ∑_{n, v} α_n β_v e(θ n v)`.

* Lemma C1 (`eventually_sum_auxLabels_eq_le`): the atoms `|α_n| ≤ ρ_A(n) ≤ L^{C₇}/n`.
* Lemma C2 (`exists_minorArc_bound`): off the arcs of denominator `≤ L^{C_arc}`, each dyadic
  box of `𝔪` is `≤ K L^{-A_m}` (WD's `MinorArcTask`), replacing PD (6.20)–(6.21).
-/


