module

public import OAI.NumberTheory.DirichletL.Inversion.InitialDyadicAssembly

@[expose] public noncomputable section

namespace OAI

open scoped SchwartzMap

namespace SevenEighths.InverseInitialDyadicAssembly

open InverseInitialArithmetic InverseInitialPhysicalMeasure InverseInitialEnergyCallerSource InverseInitialEnergyCallerWindows InverseInitialClippedColumns CenteredMomentSectorLocalization

variable {ι:Type*}[DecidableEq ι](p:ι→Eis)
  (hp:∀i,p i≠0)[∀i,(Ideal.span {p i}).IsMaximal]
  (hcop:Pairwise (Function.onFun IsCoprime (fun i=>Ideal.span {p i})))
  (hg:∀i,ConcretePrimeRowBridge.goodLambda∉Ideal.span {p i})

def windowBlock (pool)(S:Finset (Source (ι:=ι) 0))
    (w:Source (ι:=ι) 0→ℂ)(Ψ)(j)(marks)
    (W₁ W₂)(Φ)(Z D m)(k:Fin 4→ℤ)  :=
  physicalBlock p hp hcop hg
    (pointSource pool (windowSource p S cutoff Z D
      (exponent Z (k 0)) (exponent Z (k 2)) (exponent Z (k 1)) (exponent Z (k 3))))
    ((fun x=>w x*outerCutoff cutoff (sourceRelative p x Z D
      (exponent Z (k 0)) (exponent Z (k 2)) (exponent Z (k 1)) (exponent Z (k 3))))∘erasePoint)
    Ψ j marks W₁ W₂ Φ Z D m
