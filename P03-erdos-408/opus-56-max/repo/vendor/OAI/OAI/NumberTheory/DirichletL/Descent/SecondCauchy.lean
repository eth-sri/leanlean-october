module

public import OAI.NumberTheory.DirichletL.Descent.TripleMass
public import OAI.NumberTheory.DirichletL.Descent.Canonical

@[expose] public section

namespace OAI.SevenEighths.InverseMoment

open SevenEighths.InverseSecondFibers IdealMobiusDivisorSum CompletedGauss

noncomputable section

def secondLabelEnergy (K) (labels : Finset (Ideal Eis)) (rows)
    (F : SecondChild → ℂ) (γ)  :=
  ∑ f ∈ labels, (idealDivisors f).card ^(9+4*K) *
    ∑ k ∈ rows, ‖F (γ,f,k)‖^2

def secondCanonicalPolynomial {ι σ } [DecidableEq ι] [DecidableEq σ]
    (p : ι → Eis) (hp : ∀ i, p i ≠ 0) [∀ i, (Ideal.span {p i}).IsMaximal]
    (hcop : Pairwise (Function.onFun IsCoprime (fun i => Ideal.span {p i})))
    (hg : ∀ i, ConcretePrimeRowBridge.goodLambda ∉ Ideal.span {p i})
    (pool) (Ψ : OuterTriple → Eis →* ℂ) (puncture : OuterTriple → Eis)
    (slots) (lists) (a : σ → ι → ℂ)
    (W : OuterTriple → ℝ → ℂ) (X) (c : SecondChild)  :=
  finiteCanonicalMarkedRow p hp hcop hg pool (Ψ c.1) (puncture c.1)
    (primaryGenerator c.2.1) c.2.2 slots lists a (W c.1) X
