module

public import OAI.NumberTheory.DirichletL.Inversion.InitialEnergyCallerWindows

public section

namespace OAI

open scoped Classical

namespace SevenEighths.InverseInitialEnergyCallerWindowGeometry

open InverseInitialArithmetic InverseInitialEnergyCallerModes InverseInitialEnergyCallerSource InverseInitialEnergyCallerWindows ConcreteTraceCRT

variable {ι:Type*}[DecidableEq ι](p:ι→Eis)

theorem retained_source_windows
    (S:Finset (Source (ι:=ι) 0))(ψ)(lo hi:Fin 4→ℝ)
    (hψ:∀i,Function.support (ψ i)⊆Set.Icc (lo i) (hi i))
    (Z D B v θ H)(hZ:0<Z){x:Source (ι:=ι) 0}
    (hx:x∈windowSource p S ψ Z D B v θ H) :
    (sourceIdeal p x.common).absNorm ≤hi 0*Z^B ∧
    lo 1*Z^θ≤ (sourceIdeal p x.divisor).absNorm ∧
    (sourceIdeal p x.divisor).absNorm ≤hi 1*Z^θ ∧
    (sourceIdeal p x.overlap).absNorm ≤hi 2*Z^v ∧
    ‖eisEmbedding x.frequency‖^2≤hi 3*Z^H := by
  have hh (i:Fin 4) := hψ i (windowSource_four_nonzero p ∅ S ψ Z D B v θ H (show sourcePoint x ∅ ∅∈pointSource ∅ (windowSource p S ψ Z D B v θ H) by
      apply Finset.mem_biUnion.mpr
      refine ⟨x,hx,?_⟩
      apply Finset.mem_image.mpr
      simp) i)
  have h0 := hh 0
  have h1 := hh 1
  have h2 := hh 2
  have h3 := hh 3
  exact ⟨(div_le_iff₀ (Real.rpow_pos_of_pos hZ _)).mp h0.2,
    (le_div_iff₀ (Real.rpow_pos_of_pos hZ _)).mp h1.1,
    (div_le_iff₀ (Real.rpow_pos_of_pos hZ _)).mp h1.2,
    (div_le_iff₀ (Real.rpow_pos_of_pos hZ _)).mp h2.2,
    (div_le_iff₀ (Real.rpow_pos_of_pos hZ _)).mp h3.2⟩

variable (hp:∀i,p i≠0)[∀i,(Ideal.span {p i}).IsMaximal]

include hp
