module

public import OAI.NumberTheory.DirichletL.Descent.SecondSectorAssembly
public import OAI.NumberTheory.DirichletL.Descent.SecondInheritedEnergy

@[expose] public section

namespace OAI.SevenEighths.InverseMoment

open SecondPassArithmetic JointLogSeparation

noncomputable section

variable {ι σ : Type*} [DecidableEq ι] [DecidableEq σ]
  (p : ι → Eis) (hp : ∀ i, p i ≠ 0) [∀ i, (Ideal.span {p i}).IsMaximal]
  (hcop : Pairwise (Function.onFun IsCoprime (fun i => Ideal.span {p i})))
  (hg : ∀ i, ConcretePrimeRowBridge.goodLambda ∉ Ideal.span {p i})

def secondInheritedProfile {Jo Jn } (x : MarkedSecondSource ι Jo Jn)
    (Ψ) (m) (z)  :=
  actualMarkedSecondProfileData p x Ψ (m*ConcretePrimeRowBridge.idealGenerator x.quotient) z ∅ ∅

section
variable (pool : Finset ι) (Ψ : Eis →* ℂ) (m : Eis) (z : SecondRayIndex) (slots : Finset σ) (lists : σ → Finset ι) (a : σ → ι → ℂ) (ω : ℝ → ℂ) (X : ℝ) (t : Frequency × (Fin 6 → ℝ))

def secondModeLeft  :=
  secondCanonicalPolynomial p hp hcop hg pool (fun _ => secondRayMinus Ψ z)
    (actualSecondInheritedPuncture m) slots lists a
    (fun _ => childLogTest ω (-(profileHeight secondLeftSlope secondRightSlope secondKernelSlope t.1 t.2) 4)) X

def secondModeRight (c : SecondChild)  :=
  secondCanonicalPolynomial p hp hcop hg pool (fun _ => secondRayPlus Ψ z)
    (actualSecondInheritedPuncture m) slots lists a
    (fun _ => childLogTest ω ((profileHeight secondLeftSlope secondRightSlope secondKernelSlope t.1 t.2) 5)) X
    (c.1,c.2.1,-c.2.2)

end

variable {Jo Jn : ℕ} (x : MarkedSecondSource ι Jo Jn)

def secondModeOuter
    (Ψ) (m) (z)
    (G E V B X) (t : Frequency × (Fin 6 → ℝ))  :=
  secondOuterPhase (profileHeight secondLeftSlope secondRightSlope secondKernelSlope t.1 t.2)
    (secondRelativeLog (secondActualNorms p (secondInheritedProfile p x Ψ m z) ∅ ∅) G E V B X)

def secondModeBranch (u v)
    (pool) (Ψ) (m) (z)
    (slots₁ slots₂ J₁ J₂) (lists₁ lists₂) (a₁ a₂ : σ → ι → ℂ)
    (ω₁ ω₂) (G E V B X) (t)  :=
  secondModeOuter p x Ψ m z G E V B X t *
    (star (primeMark J₁ lists₁ a₁ (x.second.sourceCommon∪x.second.overlap)) *
      primeMark J₂ lists₂ a₂ (x.second.sourceCommon∪x.second.overlap)) *
    star (secondModeLeft p hp hcop hg pool Ψ m z (slots₁\J₁) lists₁ a₁ ω₁ X t (actualSecondChild p u v x)) *
    secondModeRight p hp hcop hg pool Ψ m z (slots₂\J₂) lists₂ a₂ ω₂ X t (actualSecondChild p u v x)
