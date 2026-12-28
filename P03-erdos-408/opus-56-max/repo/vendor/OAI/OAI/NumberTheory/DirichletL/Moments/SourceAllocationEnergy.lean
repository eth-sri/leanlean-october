module

public import OAI.NumberTheory.DirichletL.Moments.SourceLiveColumn
public import OAI.NumberTheory.DirichletL.Moments.GaussEnergy

public section

namespace OAI.SevenEighths.CenteredMomentSourceAllocationEnergy

open CanonicalQuadraticSieve CenteredMomentGaussEnergy

local notation "O" => ActualEisensteinCubic.O

theorem gaussPolynomial_allocation {α γ } [Fintype γ]
    (S) (a : α → O) (ha : ∀ i,Supported (Ideal.span {a i}))
    (b : γ → ℂ) (d : γ → α → ℂ) (z) :
    gaussPolynomial S a ha (fun i => ∑ B,b B*d B i) z=
      ∑ B,b B*gaussPolynomial S a ha (d B) z := by
  simp only [gaussPolynomial,Finset.sum_mul,Finset.mul_sum,mul_assoc]
  exact Finset.sum_comm
