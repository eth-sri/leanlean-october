module

public import OAI.NumberTheory.DirichletL.Moments.SecondDyadicPartition
public import OAI.NumberTheory.DirichletL.Moments.SecondRetainedRows
public import OAI.NumberTheory.DirichletL.Moments.ActiveSource

@[expose] public noncomputable section

namespace OAI

open scoped Classical SchwartzMap

namespace SevenEighths.CenteredMomentSecondActiveDyadic

open HeckeFamily CenteredMomentSecondSectorColumns CenteredMomentSectorLocalization CenteredMomentSecondWholeKernel CenteredMomentLogDyadic CenteredMomentSmooth CenteredMomentActiveSource

local notation "O" => ActualEisensteinCubic.O

section
variable (C D : Ideal O) (A : O)

def sourceLower (K : ℝ) : Fin 4→ℝ :=
  ![secondEffectiveScale C D A K,1,1,1]

def sourceUpper (K R H : ℝ) : Fin 4→ℝ :=
  ![secondEffectiveScale C D A K,max 1 (4*R/normValue A),
    max 1 (H/ Ideal.absNorm C),max 1 (H/ Ideal.absNorm D)]

def dyadicKernel (W) (K R)
    (n : Fin 4→ℤ) (h : O) (I J : Ideal O)  :=
  K /(Real.sqrt (Ideal.absNorm C) * Real.sqrt (Ideal.absNorm D) *
    Real.sqrt (dyadicScale (n 2)) * Real.sqrt (dyadicScale (n 3))) *
    retainedWeight R (normValue (A*h)) *
      wholeKernel W (fun _=>logAnnulus)
        (dyadicScale (n 0)*dyadicScale (n 1)/(dyadicScale (n 2)*dyadicScale (n 3)))
        (Real.log (secondEffectiveScale C D A K/dyadicScale (n 0)))
        (Real.log (normValue h/dyadicScale (n 1)))
        (Real.log (Ideal.absNorm I /dyadicScale (n 2)))
        (Real.log (Ideal.absNorm J /dyadicScale (n 3)))

end

theorem active_sector_norm (S) (β : Ideal O→ℂ)
    (H : ℝ) (hH : ∀I∈S,β I≠0 → (Ideal.absNorm I:ℝ)≤H)
    (C : Ideal O) (hC : C≠0) (I : sectorPool C hC (activeSource S β)) :
    (Ideal.absNorm (I:Ideal O):ℝ)∈Set.Icc 1 (max 1 (H/(Ideal.absNorm C:ℝ))) := by
  have hh := residualPool_data S β H hH C hC I (Finset.mem_filter.mp I.property).1
  grind

theorem sourceLower_pos (C D) (hC : C≠0) (hD : D≠0)
    (A) (hA : A≠0) (K) (hK : 0<K) : ∀i,0<sourceLower C D A K i := by
  intro i
  fin_cases i
  · exact secondEffectiveScale_pos C D hC hD A hA K hK
  all_goals norm_num [sourceLower]
