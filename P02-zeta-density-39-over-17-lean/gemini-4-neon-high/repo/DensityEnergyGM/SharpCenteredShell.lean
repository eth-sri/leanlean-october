module
public import DensityEnergyGM.SharpShellBudget
public import DensityEnergyGM.DifferenceEnergyGeometry

@[expose] public section

set_option autoImplicit false
noncomputable section
open Finset MeasureTheory GuthMaynard.NativeMoment
namespace Montgomery.RationalMoment

theorem card_sq_le_two_T_rpow_energy {T t₀ : ℝ}
    (hT : 2 ≤ T) (W : Finset ℝ) (hW : ∀ t ∈ W, t ∈ Set.Icc t₀ (t₀+T)) :
    (W.card : ℝ)^2 ≤ 2*T*(discreteAdditiveEnergy W:ℝ)^(1/2:ℝ) := by
  have hBase : InBaseInterval T (translateSet t₀ W) := fun t ht => by
    obtain ⟨u,hu,rfl⟩ := mem_image.mp ht; obtain ⟨hl,hh⟩ := hW u hu; exact ⟨by linarith,by linarith⟩
  have hE := card_four_le_four_height_energy hT hBase
  rw [translateSet_card,discrete_energy_translateSet] at hE
  have hEn : (0:ℝ) ≤ discreteAdditiveEnergy W := Nat.cast_nonneg _
  have hProd : 0 ≤ (T-1)*(T*(discreteAdditiveEnergy W:ℝ)) := mul_nonneg (by linarith) (by positivity)
  have hSq : (2*T*Real.sqrt (discreteAdditiveEnergy W:ℝ))^2 = 4*T^2*(discreteAdditiveEnergy W:ℝ) := by
    nlinarith [Real.sq_sqrt hEn]
  rw [← Real.sqrt_eq_rpow]
  exact (sq_le_sq₀ (sq_nonneg _) (by positivity)).mp (by nlinarith only [hE,hProd,hSq])

theorem card_sq_le_twice_sharpCenteredBudget {T t₀ L : ℝ}
    (hT : 2 ≤ T) (hL : 0 ≤ L) (W : Finset ℝ) (hW : ∀ t ∈ W, t ∈ Set.Icc t₀ (t₀+T)) :
    (W.card : ℝ)^2 ≤ 2*sharpCenteredBudget T L W.card (discreteAdditiveEnergy W) := by
  have hR := card_sq_le_two_T_rpow_energy hT W hW
  have hOther : 0 ≤ T^(4/5:ℝ)*L^(1/5:ℝ)*(W.card:ℝ)*(discreteAdditiveEnergy W:ℝ)^(1/4:ℝ)+
      T^(9/20:ℝ)*L^(4/5:ℝ)*(W.card:ℝ)*(discreteAdditiveEnergy W:ℝ)^(1/4:ℝ) := by positivity
  unfold sharpCenteredBudget; linarith

theorem centered_shell_of_local (w : MathCollab.Density.ReflectionCutoff)
    {A : ℕ} (hA : 1 < A) {η : ℝ} (hη : 0 < η)
    (localB : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) (centB : ℝ → ℝ → ℝ → ℝ → ℝ)
    (hLocalB : ∃ C : ℝ, 0 < C ∧ ∀ T t₀ L H : ℝ, 2 ≤ T → Real.sqrt T ≤ L → 0 < H → H ≤ 2*T →
      ∀ W : Finset ℝ, (∀ t ∈ W, t ∈ Set.Icc t₀ (t₀+T)) →
      (∀ t ∈ W, ∀ u ∈ W, t ≠ u → 1 ≤ |t-u|) →
      MathCollab.Density.localReflectionEnergy L H W ≤
        C*T^η*localB T L H W.card (discreteAdditiveEnergy W))
    (hScale : ∀ {T L H R E : ℝ}, 0 < T → 0 < L → 0 < H → H ≤ 2*T → 0 ≤ R → 0 ≤ E →
      L^2/H*localB T L H R E ≤ 2*centB T L R E)
    (hB0 : ∀ {T L R E : ℝ}, 0 ≤ T → 0 ≤ L → 0 ≤ R → 0 ≤ E → 0 ≤ centB T L R E) :
    ∃ C B : ℝ, 0 < C ∧ 0 ≤ B ∧ ∀ T t₀ L H : ℝ,
      2 ≤ T → Real.sqrt T ≤ L → 0 < H → H ≤ 2*T → ∀ W : Finset ℝ,
      (∀ t ∈ W, t ∈ Set.Icc t₀ (t₀+T)) →
      (∀ t ∈ W, ∀ u ∈ W, t ≠ u → 1 ≤ |t-u|) →
      MathCollab.Density.shellEnergy w L H W ≤
        C*T^η*centB T L W.card (discreteAdditiveEnergy W)+B*(W.card:ℝ)^2*L^(2-2*(A:ℝ)) := by
  obtain ⟨C,hC,hBound⟩ := hLocalB
  obtain ⟨B,hB,hRef⟩ := MathCollab.Density.uniform_reflection w hA
  let F : ℝ := (20000/Real.pi^2)*(MathCollab.Density.mellinMass w)^2
  refine ⟨1+2*F*C,4*B^2,by positivity,by positivity,?_⟩
  intro T t₀ L H hT hL hH hHT W hW hSep
  have hTp : 0 < T := by linarith
  have hLp : 0 < L := (Real.sqrt_pos.mpr hTp).trans_le hL
  have hMain : F*(L^2/H)*MathCollab.Density.localReflectionEnergy L H W ≤
      (2*F*C)*T^η*centB T L W.card (discreteAdditiveEnergy W) := by
    calc _ ≤ F*(L^2/H)*(C*T^η*localB T L H W.card (discreteAdditiveEnergy W)) :=
          mul_le_mul_of_nonneg_left (hBound T t₀ L H hT hL hH hHT W hW hSep) (by positivity)
      _ = (F*C*T^η)*(L^2/H*localB T L H W.card (discreteAdditiveEnergy W)) := by ring
      _ ≤ (F*C*T^η)*(2*centB T L W.card (discreteAdditiveEnergy W)) :=
          mul_le_mul_of_nonneg_left (hScale hTp hLp hH hHT (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (by positivity)
      _ = _ := by ring
  have hBudget := hB0 hTp.le hLp.le (Nat.cast_nonneg W.card) (Nat.cast_nonneg (discreteAdditiveEnergy W))
  exact (hRef L H W hLp hH).1.trans (add_le_add (hMain.trans (by gcongr; linarith)) le_rfl)

theorem centered_shell_sharp (w : MathCollab.Density.ReflectionCutoff)
    {A : ℕ} (hA : 1 < A) {η : ℝ} (hη : 0 < η) :
    ∃ C B : ℝ, 0 < C ∧ 0 ≤ B ∧ ∀ T t₀ L H : ℝ,
      2 ≤ T → Real.sqrt T ≤ L → 0 < H → H ≤ 2*T → ∀ W : Finset ℝ,
      (∀ t ∈ W, t ∈ Set.Icc t₀ (t₀+T)) →
      (∀ t ∈ W, ∀ u ∈ W, t ≠ u → 1 ≤ |t-u|) →
      MathCollab.Density.shellEnergy w L H W ≤
        C*T^η*sharpCenteredBudget T L W.card (discreteAdditiveEnergy W)+
          B*(W.card:ℝ)^2*L^(2-2*(A:ℝ)) :=
  centered_shell_of_local w hA hη sharpLocalReflectionBudget sharpCenteredBudget
    (reflection_local_energy_sharp hη) sharp_shell_budget_le sharpCenteredBudget_nonneg

end Montgomery.RationalMoment
