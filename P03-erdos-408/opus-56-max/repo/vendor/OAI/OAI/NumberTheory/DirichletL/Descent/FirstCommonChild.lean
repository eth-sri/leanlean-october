module

public import OAI.NumberTheory.DirichletL.Descent.FirstCommonColumns

@[expose] public section

namespace OAI.SevenEighths.InverseMoment

open FirstPassCubeLabels FirstCauchyArithmetic FourierBridge

noncomputable section

variable {ι : Type*} [DecidableEq ι]
  (p : ι → Eis) (hp : ∀ i, p i ≠ 0) [∀ i, (Ideal.span {p i}).IsMaximal]
  (hg : ∀ i, ConcretePrimeRowBridge.goodLambda ∉ Ideal.span {p i})

variable (hcop : Pairwise (Function.onFun IsCoprime (fun i => Ideal.span {p i})))

variable (B : Finset ι) (v : ι → ℕ) (ε₁ ε₂ : ι → Bool) (negative : Bool) (C : Finset ι → ℂ)

def firstBareCubeCoefficient (d : Eis)  :=
  if negative then cubeMinusCoefficient p hp hcop hg B v ε₁ ε₂ C d
  else cubePlusCoefficient p hp hcop hg B v ε₁ ε₂ C d

theorem firstBareCubeCoefficient_window (V) (y) (t) (d) :
    (fun S => firstBareCubeCoefficient p hp hg hcop B v ε₁ ε₂ negative C d S *
      if negative then star (V (y S)*logPhase t (y S)) else V (y S)*logPhase t (y S)) =
    cubeLogCoefficient p hp hcop hg B v ε₁ ε₂ negative C V y (-t) d := by
  funext S
  cases negative <;>
    simp only [firstBareCubeCoefficient,cubeLogCoefficient,cubeMinusCoefficient,cubePlusCoefficient,
      firstPassColumnMinus,firstPassColumnPlus,logTwistMinus,logTwistPlus,
      Bool.false_eq_true,ite_false,ite_true,show logPhase (-t) (- y S) = logPhase t (y S) by
          unfold logPhase
          simp] <;> ring
