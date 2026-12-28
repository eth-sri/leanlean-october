module

public import OAI.NumberTheory.DirichletL.Hecke.SignalIdentity
public import OAI.NumberTheory.DirichletL.Hecke.PrimitiveSupremum
public import OAI.NumberTheory.DirichletL.Hecke.Dirichlet

@[expose] public noncomputable section

namespace OAI

open Filter Asymptotics

open scoped Classical

namespace SevenEighths.HeckeCommonProbe

open HeckeFamily HeckeZeroSupremum

def PrimitiveContract (ω σ : ℝ)  :=
  ∀ η, FiniteFourier.IsPrimitiveOnIdeals η.residue →
    ∃ χ H J,
      (∀ I, idealCoeff χ I = if IsCoprime I χ.modulus then idealCoeff η I else 0) ∧
      AnalyticOnNhd ℂ H {s : ℂ | 7/8 < s.re} ∧
      (∀ s, 7/8 < s.re → ‖H s - 1‖ ≤ 1/2) ∧
      J =O[atTop] (fun x => x^(3/16+ω)) ∧
      (fun x => J x - HeckeSignal.signal χ H (-11/16) x) =O[atTop]
        fun x => x^(beta-11/16-σ)

def UniformCommonProbe  :=
  7/8 < beta → ∃ ω σ,
    0 < ω ∧ ω < beta-7/8 ∧ 0 < σ ∧ PrimitiveContract ω σ
