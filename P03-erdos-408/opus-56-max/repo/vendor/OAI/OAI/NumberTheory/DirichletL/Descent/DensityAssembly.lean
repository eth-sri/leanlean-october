module

public import OAI.NumberTheory.DirichletL.Descent.ProfileIntegral

public section

namespace OAI.SevenEighths.InverseMoment

open MeasureTheory FourierBridge JointLogSeparation

noncomputable section

theorem integrable_density_mode {ι } [Fintype ι]
    (D) (hD : Integrable D) (a₁ a₂ ak y) :
    Integrable (fun z : Frequency × (ι → ℝ) => D z *
      pureProfileMode a₁ a₂ ak y z.1 z.2) := hD.mul_bdd (show Continuous (fun z : Frequency × (ι → ℝ) => pureProfileMode a₁ a₂ ak y z.1 z.2) by
      unfold pureProfileMode logPhase
      fun_prop).aestronglyMeasurable
    (Filter.Eventually.of_forall (fun z => (pureProfileMode_norm a₁ a₂ ak y z.1 z.2).le))

theorem density_finite_sum {ι κ } [Fintype ι] (s)
    (D) (hD : Integrable D) (a₁ a₂ ak)
    (c : κ → ℂ) (y : κ → ι → ℝ) :
    ∑ k ∈ s,c k * ∫ z : Frequency × (ι → ℝ),D z*pureProfileMode a₁ a₂ ak (y k) z.1 z.2 =
    ∫ z : Frequency × (ι → ℝ),D z * ∑ k ∈ s,c k*pureProfileMode a₁ a₂ ak (y k) z.1 z.2 := by
  simp only [← integral_const_mul]
  rw [← integral_finsetSum s (fun k hk => (integrable_density_mode D hD a₁ a₂ ak _).const_mul (c k))]
  apply integral_congr_ae
  filter_upwards with z
  rw [Finset.mul_sum]
  grind
