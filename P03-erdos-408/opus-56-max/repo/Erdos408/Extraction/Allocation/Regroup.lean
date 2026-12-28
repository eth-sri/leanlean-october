module

public import Erdos408.Extraction.Allocation.Coefficients

/-!
# Regrouping the proxy sum by the product

Group the `j`-tuples of the proxy sum by `w = m₁ ⋯ m_j - 1`. The cutoff
forces `x/κ ≤ w ≤ κ x`, so every factorization of `w + 1` lies in the box
`[1, κ x + 1]^j`, and
`Prox_j = ∑_{1 ≤ w ≤ κ x} Φ(w/x) P(w) (f_𝔟(w) - C_𝔟) A_j(w + 1)`.
-/


