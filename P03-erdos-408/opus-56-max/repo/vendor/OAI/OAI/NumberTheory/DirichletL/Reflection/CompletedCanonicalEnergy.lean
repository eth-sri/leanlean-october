module

public import OAI.NumberTheory.DirichletL.Reflection.CanonicalFrozenEnergy
public import OAI.NumberTheory.DirichletL.Reflection.CompletedFiberSource
public import OAI.NumberTheory.DirichletL.Reflection.CanonicalCellArithmetic

public section

namespace OAI.SevenEighths.InverseReflectedPhase

open CompletedGauss

noncomputable section

universe v

lemma maximal_prime_level_coprime (P : Ideal Eis) (hP : P.IsMaximal)
    (hg : ConcretePrimeRowBridge.goodLambda∉P) (Q₀ : Ideal Eis) (c : Eis)
    (hc : Ideal.span {c}=Ideal.span {(9:Eis)}*Q₀) (hQ : IsCoprime Q₀ P) :
    IsCoprime (Ideal.span {(9:Eis)*c}) P := by
  let S : PrimeFamily Unit := ⟨fun _ => P,fun _ => hP,fun _ => hg⟩
  exact S.level_coprime Q₀ c hc (fun _ => hQ) ()

lemma original_powerful_norm_le (J : Ideal Eis) (hJ : J≠0) :
    Ideal.absNorm (rowPowerfulPart J) ≤(Ideal.absNorm J:ℝ) := by
  have he := congrArg (fun I => (Ideal.absNorm I:ℝ)) (row_powerful_simple_product J hJ)
  simp only [map_mul,Nat.cast_mul] at he
  have hs := QuadraticMainBoundary.norm_one_le (rowSimplePart_ne_zero J)
  nlinarith
