module

public import OAI.NumberTheory.DirichletL.Reflection.CoprimeSource

@[expose] public section

namespace OAI.SevenEighths.InverseReflectedPhase

open ActualEisensteinCubic CubicEisenstein CanonicalQuadraticSieve

noncomputable section

variable {φ σ : Type*} [Fintype φ] [Fintype σ] {N a c : Eis} {mode : Bool}

def weightedFinitePhysicalKernelRow (F : PrimeFamily φ) (K : Ideal Eis) (hK : Admissible K)
    (S : Ideal Eis→PrimeFamily σ) (jF) (Pset nset bset : Finset (Ideal Eis))
    (D : ∀ P : Pset, IsCoprime K P.val →
      ControlledStratumArithmetic (F.reflected K hK (S P.val)).generator N a c mode)
    (s) (hc : c≠0)
    (u) (m) (windows) (QK QP Qn Qb)
    (W) (θ X) (r₀ aw₀ : Ideal Eis→ℂ) (w₀ : Ideal Eis→Ideal Eis→ℂ)  :=
  ∑ x : CoprimeSourceIndex K Pset nset bset,
    r₀ K*aw₀ x.1.val.val*w₀ x.2.1.val x.2.2.val *actualKernelSourceTerm F K hK (S x.1.val.val) jF (D x.1.val x.1.property) s hc
      u m x.2.1.val x.2.2.val windows QK QP Qn Qb W θ X
