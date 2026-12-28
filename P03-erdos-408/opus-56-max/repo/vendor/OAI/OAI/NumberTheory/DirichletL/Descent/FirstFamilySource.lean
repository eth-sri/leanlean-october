module

public import OAI.NumberTheory.DirichletL.Descent.FirstFamilyEnergy
public import OAI.NumberTheory.DirichletL.Descent.FirstBalancedSource

@[expose] public section

namespace OAI.SevenEighths.InverseMoment

open ActualEisensteinCubic FirstPassCubeLabels JointLogSeparation MeasureTheory

open scoped SchwartzMap

noncomputable section

variable {ι κ : Type*} [DecidableEq ι]
  (p : ι → Eis) [∀ i,(Ideal.span {p i}).IsMaximal]
  (hg : ∀ i,ConcretePrimeRowBridge.goodLambda ∉ Ideal.span {p i})

theorem integrable_first_block_density (F) (selector C₁ C₂)
    (ω₁ ω₂) (A₁ A₂ C R) (d h) (s)
    (density) (hDensity : Integrable density) :
    Integrable (fun z => density z*
      firstBlockedSeparatedRow p hg F selector C₁ C₂ ω₁ ω₂ A₁ A₂ C R d h s z) := by
  let coef (j : FirstCommonIndex ι) :=
    selector j.2.1*firstCommonWeight p hg C₁ C₂ h j *
      (ω₁ (primeProductNorm p j.2.2.1/s 7)*ω₂ (primeProductNorm p j.2.2.2/s 8))
  rw [show (fun z => density z* firstBlockedSeparatedRow p hg F selector C₁ C₂ ω₁ ω₂ A₁ A₂ C R d h s z) = fun z => ∑ j∈firstCommonIndices F,coef j*(density z* pureProfileMode firstLeftSlope firstRightSlope firstKernelSlope (firstRelativeLog (firstCommonNorms p A₁ A₂ C R d h j) s) z.1 z.2) by
      funext z
      rw [←first_block_modes_eq_columns]
      simp only [Finset.mul_sum]
      grind]
  exact integrable_finsetSum _ (fun j hj => (integrable_density_mode density hDensity
    firstLeftSlope firstRightSlope firstKernelSlope
    (firstRelativeLog (firstCommonNorms p A₁ A₂ C R d h j) s)).const_mul (coef j))

def firstFamilyPhysicalRows (source) (F)
    (selector C₁ C₂ : κ → Finset ι → ℂ) (w : κ → ℂ)
    (W₁ W₂ : ℝ → ℂ) (Φ) (A₁ A₂ C R : κ → ℝ) (K)
    (d h : κ → Eis) (s : Fin 9 → ℝ)  :=
  ∑ x∈source,w x*firstBlockedPhysicalRows p hg F (selector x) (C₁ x) (C₂ x)
    (fun y => W₁ (y/(s 0*s 2*s 5*s 7))) (fun y => W₂ (y/(s 1*s 2*s 5*s 8)))
    Φ (A₁ x) (A₂ x) (C x) (R x) K (d x) (h x)
