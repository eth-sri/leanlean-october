module

public import OAI.NumberTheory.DirichletL.Descent.FullProfile

@[expose] public section

namespace OAI.SevenEighths.InverseMoment

open EisensteinSchwartzPoisson

open scoped SchwartzMap

noncomputable section

variable (W₁ W₂ : ℝ → ℂ) (Φ : 𝓢(ℝ,ℂ)) (V : Fin 9 → ℝ → ℂ) (R : ℝ) (q : Fin 9 → ℝ)

def firstNormProfile  :=
  (∏ i, V i (Real.log (q i))) * W₁ (q 0*q 2*q 5*q 7) *
    W₂ (q 1*q 2*q 5*q 8) *
    paperRadialFourier Φ (R*q 6/(q 3*q 4* q 5 ^2*q 7*q 8)) /
      (q 3 * Real.sqrt (q 4) * q 5 *
        Real.sqrt (q 7) * Real.sqrt (q 8))

theorem firstPoissonProfile_log (hq : ∀ i, 0 < q i) :
    firstPoissonProfile W₁ W₂ Φ V R (fun i => Real.log (q i)) =
      firstNormProfile W₁ W₂ Φ V R q := by
  unfold firstPoissonProfile firstNormProfile
  rw [show ∑ i, firstLeftSlope i * Real.log (q i) = Real.log (q 0)+Real.log (q 2)+Real.log (q 5)+Real.log (q 7) by
      simp [Fin.sum_univ_succ,firstLeftSlope]
      ring,show ∑ i, firstRightSlope i * Real.log (q i) = Real.log (q 1)+Real.log (q 2)+Real.log (q 5)+Real.log (q 8) by
      simp [Fin.sum_univ_succ,firstRightSlope]
      ring,show ∑ i, firstKernelSlope i * Real.log (q i) = Real.log (q 6) - (Real.log (q 3)+Real.log (q 4)+Real.log (q 5)+ Real.log (q 5)+Real.log (q 7)+Real.log (q 8)) by
      simp [Fin.sum_univ_succ,firstKernelSlope]
      ring]
  simp only [Real.exp_add,Real.exp_sub,Real.exp_log (hq _)]
  rw [show R*(q 6/(q 3*q 4*q 5*q 5*q 7*q 8)) =
    R*q 6/(q 3*q 4* q 5 ^2*q 7*q 8) from by ring]
  simp only [Fin.prod_univ_succ,firstRootWindows,inverseNormWindow,inverseRootWindow,
    Matrix.cons_val_zero,Matrix.cons_val_succ,Fin.isValue,Real.exp_log (hq _),
    Fin.prod_univ_zero,mul_one]
  grind
