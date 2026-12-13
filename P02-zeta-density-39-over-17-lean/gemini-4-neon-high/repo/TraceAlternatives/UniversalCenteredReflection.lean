module
public import TraceAlternatives.UniversalReflectionSecond
public import DensityEnergyGM.SharpCenteredReflection

@[expose] public section

set_option autoImplicit false
noncomputable section
open Finset MeasureTheory
namespace Montgomery.RationalMoment

def universalLocalReflectionBudget (T L H R E : ℝ) : ℝ :=
  universalShortProfile T (H/L) R E

theorem reflection_local_energy_universal {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ,0<C ∧ ∀ T t₀ L H : ℝ,2≤T → Real.sqrt T≤L → 0<H → H≤2*T →
      ∀ W : Finset ℝ,(∀ t∈W,t∈Set.Icc t₀ (t₀+T)) →
        (∀ t∈W,∀ u∈W,t≠u → 1≤|t-u|) →
        MathCollab.Density.localReflectionEnergy L H W ≤
          C*T^η*universalLocalReflectionBudget T L H W.card (discreteAdditiveEnergy W) :=
  reflection_local_energy_of_pair hη (K := 8) (by norm_num) universalLocalReflectionBudget
    (fun T M R E => universalShortProfile T M R E)
    (fun _ _ _ _ _ _ _ _ _ _ => by unfold universalLocalReflectionBudget universalShortProfile universalShortSublinearProfile; positivity)
    (by
      obtain ⟨C,hC,hb⟩ := reflection_complete_pair_energy_universal hη
      exact ⟨C,hC,fun T t₀ hT M hM0 hMT W hW _ => hb T t₀ hT M hM0 hMT W hW⟩)
    fun T L H hT hLp hH M _ hMU W => by
      have hh := universalShortProfile_mono (by linarith) (by linarith : T ≤ 2*T)
        (Nat.cast_nonneg M) hMU (Nat.cast_nonneg W.card) (Nat.cast_nonneg (discreteAdditiveEnergy W))
      have hs := universalShortProfile_scale (by norm_num : (1:ℝ) ≤ 2) (by linarith : 0 ≤ T)
        (div_pos hH hLp).le (Nat.cast_nonneg W.card) (Nat.cast_nonneg (discreteAdditiveEnergy W))
      norm_num only [pow_succ,pow_zero,mul_one] at hs
      exact hh.trans hs

end Montgomery.RationalMoment
