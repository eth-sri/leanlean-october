module

public import OAI.NumberTheory.DirichletL.Inversion.InitialEnergyCallerWindowGeometry
public import OAI.NumberTheory.DirichletL.Inversion.InitialEnergyCallerClipping

public section

namespace OAI

open FirstPassCubeLabels

namespace SevenEighths.InverseInitialEnergyCallerState

open InverseInitialArithmetic InverseInitialEnergyCallerWindows InverseInitialQuotientGeometry

variable {ι:Type*}[DecidableEq ι](p:ι→Eis)

theorem window_quotient_subset_retained
    (S:Finset (Source (ι:=ι) 0))(ψ)(Z D B v θ H) :
    quotientSet p (windowSource p S ψ Z D B v θ H) ⊆
      quotientSet p (retained p S (fun _=>1) (ψ 0) (ψ 1) Z B θ) :=
  Finset.image_subset_image (by
      intro x hx
      refine Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).1,?_⟩
      have hn := (Finset.mem_filter.mp hx).2
      have hh := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hn).1).1
      change ψ 0 ((sourceIdeal p x.common).absNorm /Z^B)*
        ψ 1 ((sourceIdeal p x.divisor).absNorm /Z^θ)≠0 at hh
      simpa only [sourceWeight,one_mul] using hh)

variable (hp:∀i,p i≠0)

include hp
