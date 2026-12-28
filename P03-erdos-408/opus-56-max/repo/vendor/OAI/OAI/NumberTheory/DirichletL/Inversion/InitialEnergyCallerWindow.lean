module

public import OAI.NumberTheory.DirichletL.Inversion.InitialEnergyCallerPool
public import OAI.NumberTheory.DirichletL.Inversion.InitialRawDictionary

@[expose] public noncomputable section

namespace OAI

open CanonicalQuadraticSieve ConcretePrimeRowBridge SevenEighths.InverseInitialOverlap SevenEighths.InverseInitialKernelBridge

open scoped Classical

namespace SevenEighths.InverseInitialEnergyCallerWindow

section
variable (Z r b : ℝ)

def originalSource : Finset (Ideal Eis) :=
  (idealsUpTo ⌈Z^r*b⌉₊).filter Supported

theorem originalSource_supported :
    ∀n∈originalSource Z r b,Squarefree n→Supported n := by
  intro n hn _
  exact (Finset.mem_filter.mp hn).2

end

theorem reconstructed_mem_originalSource
    (W) (Z r z G b) (hZ : 0<Z) (hW : ∀x,W x≠0→x≤b)
    {P j c : Ideal Eis} (hP : Admissible P) (hj : j∣P)
    (hc : Admissible c) (hPc : residual P j∣c)
    (hlive : residualOverlapWindow P j W Z z G ((c.absNorm:ℝ)/Z^(r+z-2*G))≠0) :
    reconstruct P j c∈originalSource Z r b := by
  have hs := (supported_mul_iff _ _).mpr
      ⟨admissible_supported (admissible_of_dvd hP hj),
        admissible_supported (admissible_of_dvd hc (idealQuotient_dvd hPc))⟩
  apply Finset.mem_filter.mpr
  refine ⟨InverseInitialRawDictionary.finite_source_cover W (Z^r) b
    (Real.rpow_pos_of_pos hZ r) hW _ hs.1 ?_,hs⟩
  rwa [show residualOverlapWindow P j W Z z G ((c.absNorm:ℝ)/Z^(r+z-2*G)) = W (((reconstruct P j c).absNorm:ℝ)/Z^r) by
      unfold residualOverlapWindow
      rw [←scaled_cutoff_argument hP.2.1 hj hPc hZ r z G]] at hlive
