module
public import TraceAlternatives.CubeReflectionSecond
public import DensityEnergyGM.SharpCenteredReflection

@[expose] public section

set_option autoImplicit false
noncomputable section
open Finset MeasureTheory
namespace Montgomery.RationalMoment

def cubeLocalReflectionBudget (T L H R E : ℝ) : ℝ :=
  ((H/L)^2+T^(1/3:ℝ)*(H/L))*R^(2/3:ℝ)*E^(1/3:ℝ)

theorem reflection_local_energy_cube {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ,0<C ∧ ∀ T t₀ L H : ℝ,2≤T → Real.sqrt T≤L → 0<H → H≤2*T →
      ∀ W : Finset ℝ,(∀ t∈W,t∈Set.Icc t₀ (t₀+T)) →
        (∀ t∈W,∀ u∈W,t≠u → 1≤|t-u|) →
        MathCollab.Density.localReflectionEnergy L H W ≤
          C*T^η*cubeLocalReflectionBudget T L H W.card (discreteAdditiveEnergy W) :=
  reflection_local_energy_of_pair hη (K := 4) (by norm_num) cubeLocalReflectionBudget
    (fun T M R E => ((M:ℝ)^2+T^(1/3:ℝ)*M)*R^(2/3:ℝ)*E^(1/3:ℝ))
    (fun _ _ _ _ _ _ _ _ _ _ => by unfold cubeLocalReflectionBudget; positivity)
    (by
      obtain ⟨C,hC,hb⟩ := reflection_complete_pair_energy_cube hη
      exact ⟨C,hC,fun T t₀ hT M hM0 hMT W hW _ => (hb T t₀ hT M hM0 hMT W hW).trans_eq (by ring)⟩)
    fun T L H hT hLp hH M _ hMU W => by
      have hX : 0 < H/L := div_pos hH hLp
      have hSq : (M:ℝ)^2 ≤ 4*(H/L)^2 := by
        have := pow_le_pow_left₀ (Nat.cast_nonneg M : (0:ℝ) ≤ M) hMU 2; nlinarith
      have hLin := mul_le_mul_of_nonneg_left hMU (Real.rpow_nonneg (by linarith : 0 ≤ T) (1/3:ℝ))
      have hQuad : (M:ℝ)^2+T^(1/3:ℝ)*M ≤ 4*((H/L)^2+T^(1/3:ℝ)*(H/L)) := by
        nlinarith [mul_nonneg (Real.rpow_nonneg (by linarith : 0 ≤ T) (1/3:ℝ)) hX.le]
      calc _ ≤ (4*((H/L)^2+T^(1/3:ℝ)*(H/L)))*(W.card:ℝ)^(2/3:ℝ)*(discreteAdditiveEnergy W:ℝ)^(1/3:ℝ) := by gcongr
        _ = _ := by unfold cubeLocalReflectionBudget; ring

end Montgomery.RationalMoment
