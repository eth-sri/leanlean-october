module

public import Erdos821.P3Clean.QuantitativeScales
public import Erdos821.P3Clean.UniformComparison

/-! Big-prime exponential separation makes the signed perturbation negligible. -/

@[expose] public noncomputable section

namespace Erdos821.P3Clean

open Erdos821.Blueprint.Graph

def comparisonPolynomial (F : FixedData) (J : ℕ)  :=
  20 * (J + F.ell) * F.C₀ + 6 * F.C₀ * J * (J + F.ell) / F.vMin
