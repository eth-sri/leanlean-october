module

public import Erdos821.S34.ProductDyads

@[expose] public section

open Filter

namespace Erdos821.S34Core

noncomputable section

open Blueprint.Analytic

def atomExponent (P : Geometry) (m)  :=
  P.C₀ * (Real.log (Nat.factorial m) + m * Real.log (max 1 P.vmin⁻¹))
