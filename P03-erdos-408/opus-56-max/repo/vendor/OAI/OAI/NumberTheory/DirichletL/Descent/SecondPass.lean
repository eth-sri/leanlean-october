module

public import OAI.NumberTheory.DirichletL.Descent.Canonical
public import OAI.NumberTheory.DirichletL.Descent.SecondEnergy

@[expose] public section

namespace OAI.SevenEighths.InverseMoment

open FirstPassCubeLabels

noncomputable section

variable {ι σ : Type*} [DecidableEq ι] [DecidableEq σ]
  (p : ι → Eis) (hp : ∀ i, p i ≠ 0) [∀ i, (Ideal.span {p i}).IsMaximal]
  (hcop : Pairwise (Function.onFun IsCoprime (fun i => Ideal.span {p i})))
  (hg : ∀ i, ConcretePrimeRowBridge.goodLambda ∉ Ideal.span {p i})

def canonicalMarkedSplit (F V A) (Ψ) (m r c d e k)
    (slots) (lists) (a : σ → ι → ℂ)
    (W) (X)  :=
  ∑ J ∈ slots.powerset, primeMark J lists a (A ∪ V) *
    finiteCanonicalMarkedRow p hp hcop hg F Ψ (m * r)
      (c * e * ∏ i ∈ V, p i) (d * e * k)
      (slots \ J) (fun i => lists i \ A) a W (X / primeProductNorm p V)
