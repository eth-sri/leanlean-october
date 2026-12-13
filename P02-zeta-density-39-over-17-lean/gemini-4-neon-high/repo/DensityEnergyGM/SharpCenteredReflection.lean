module
public import DensityEnergyGM.SharpReflectionSecond

@[expose] public section

set_option autoImplicit false
noncomputable section
open Finset MeasureTheory
namespace Montgomery.RationalMoment

def sharpLocalReflectionBudget (T L H R E : ℝ) : ℝ :=
  (H/L)^2*E^(1/2:ℝ)+R*E^(1/4:ℝ)*((H/L)^(9/5:ℝ)+T^(1/4:ℝ)*(H/L)^(6/5:ℝ))

theorem reflection_local_energy_of_pair {η K : ℝ} (hη : 0 < η) (hK : 0 < K)
    (budget : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) (pairB : ℝ → ℕ → ℝ → ℝ → ℝ)
    (hB0 : ∀ T L H R E, 0 < T → 0 < L → 0 < H → 0 ≤ R → 0 ≤ E → 0 ≤ budget T L H R E)
    (hBound_ex : ∃ C : ℝ, 0 < C ∧ ∀ T t₀ : ℝ, 2 ≤ T → ∀ M : ℕ, 0 < M → (M:ℝ) ≤ 4*Real.sqrt T →
      ∀ W : Finset ℝ, (∀ t ∈ W, t ∈ Set.Icc t₀ (t₀+T)) → (∀ t ∈ W, ∀ u ∈ W, t ≠ u → 1 ≤ |t-u|) →
      MathCollab.Density.completePairEnergy M W ≤ C*T^η*pairB T M W.card (discreteAdditiveEnergy W))
    (hMono : ∀ T L H : ℝ, 2 ≤ T → 0 < L → 0 < H → ∀ M : ℕ, 0 < M → (M:ℝ) ≤ 2*(H/L) →
      ∀ W : Finset ℝ, pairB T M W.card (discreteAdditiveEnergy W) ≤ K*budget T L H W.card (discreteAdditiveEnergy W)) :
    ∃ C : ℝ, 0 < C ∧ ∀ T t₀ L H : ℝ, 2 ≤ T → Real.sqrt T ≤ L → 0 < H → H ≤ 2*T →
      ∀ W : Finset ℝ, (∀ t ∈ W, t ∈ Set.Icc t₀ (t₀+T)) →
      (∀ t ∈ W, ∀ u ∈ W, t ≠ u → 1 ≤ |t-u|) →
      MathCollab.Density.localReflectionEnergy L H W ≤
        C*T^η*budget T L H W.card (discreteAdditiveEnergy W) := by
  obtain ⟨C,hC,hBound⟩ := hBound_ex
  refine ⟨30*K*C,by positivity,?_⟩
  intro T t₀ L H hT hL hH hHT W hW hSep
  have hTp : 0 < T := by linarith
  have hLp : 0 < L := (Real.sqrt_pos.mpr hTp).trans_le hL
  let X : ℝ := H/L
  have hX : 0 < X := div_pos hH hLp
  have hXbound : X ≤ 2*Real.sqrt T := (div_le_iff₀ hLp).mpr <| by
    nlinarith [Real.sq_sqrt hTp.le, mul_nonneg (sub_nonneg.mpr hL) (Real.sqrt_nonneg T)]
  let S := budget T L H W.card (discreteAdditiveEnergy W)
  have hS := hB0 T L H W.card (discreteAdditiveEnergy W) hTp hLp hH (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  open MathCollab.Density in
  have hBlock (M : ℕ) (hM : M ∈ reflectionBlocks L H) :
      (∑' j : ℤ, completePairEnergy M (localSet W H j)) ≤ 3*K*(C*T^η*S) := by
    obtain ⟨hM0,_,hMhi⟩ := reflectionBlock_scale_bounds hLp hH hM
    have hMU : (M:ℝ) ≤ 2*X := hMhi.trans <| by
      dsimp [X]; rw [← mul_div_assoc]
      exact (div_le_div_iff₀ (by positivity : 0 < Real.pi*L) hLp).mpr (by nlinarith [Real.pi_gt_three, mul_pos hH hLp])
    have h := hBound T t₀ hT M hM0 (by linarith) W hW hSep
    have hm := hMono T L H hT hLp hH M hM0 hMU W
    exact (reflection_local_pair_le_three hH M W).trans
      ((mul_le_mul_of_nonneg_left (h.trans (mul_le_mul_of_nonneg_left hm (by positivity))) (by norm_num)).trans_eq (by ring))
  open MathCollab.Density in
  calc localReflectionEnergy L H W ≤ ∑ _M ∈ reflectionBlocks L H, 3*K*(C*T^η*S) := sum_le_sum hBlock
    _ = ((reflectionBlocks L H).card:ℝ)*(3*K*(C*T^η*S)) := by simp
    _ ≤ 10*(3*K*(C*T^η*S)) := mul_le_mul_of_nonneg_right (by exact_mod_cast reflectionBlocks_card_le hLp hH) (by positivity)
    _ = _ := by ring

theorem reflection_local_energy_sharp {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ,0<C ∧ ∀ T t₀ L H : ℝ,2≤T → Real.sqrt T≤L → 0<H → H≤2*T →
      ∀ W : Finset ℝ,(∀ t∈W,t∈Set.Icc t₀ (t₀+T)) →
        (∀ t∈W,∀ u∈W,t≠u → 1≤|t-u|) →
        MathCollab.Density.localReflectionEnergy L H W ≤
          C*T^η*sharpLocalReflectionBudget T L H W.card (discreteAdditiveEnergy W) :=
  reflection_local_energy_of_pair hη (K := 4) (by norm_num) sharpLocalReflectionBudget
    (fun T M R E => (M:ℝ)^2*E^(1/2:ℝ)+R*E^(1/4:ℝ)*((M:ℝ)^(9/5:ℝ)+T^(1/4:ℝ)*(M:ℝ)^(6/5:ℝ)))
    (fun _ _ _ _ _ _ _ _ _ _ => by unfold sharpLocalReflectionBudget; positivity)
    (reflection_complete_pair_energy_sharp hη)
    fun T L H hT hLp hH M _ hMU W => by
      have hX : 0 < H/L := div_pos hH hLp
      have hSq : (M:ℝ)^2 ≤ 4*(H/L)^2 := by
        have := pow_le_pow_left₀ (Nat.cast_nonneg M : (0:ℝ) ≤ M) hMU 2; nlinarith
      have hPow (q : ℝ) (hq : 0 ≤ q) (hq2 : q ≤ 2) : (M:ℝ)^q ≤ 4*(H/L)^q := by
        calc _ ≤ (2*(H/L))^q := Real.rpow_le_rpow (Nat.cast_nonneg M) hMU hq
          _ = (2:ℝ)^q*(H/L)^q := Real.mul_rpow (by norm_num) hX.le
          _ ≤ 4*(H/L)^q := mul_le_mul_of_nonneg_right (by
              have hh := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hq2
              norm_num at hh; exact hh) (by positivity)
      calc _ ≤ (4*(H/L)^2)*(discreteAdditiveEnergy W:ℝ)^(1/2:ℝ)+
            (W.card:ℝ)*(discreteAdditiveEnergy W:ℝ)^(1/4:ℝ)*
              ((4*(H/L)^(9/5:ℝ))+T^(1/4:ℝ)*(4*(H/L)^(6/5:ℝ))) := by
            gcongr; exact hPow _ (by norm_num) (by norm_num); exact hPow _ (by norm_num) (by norm_num)
        _ = _ := by unfold sharpLocalReflectionBudget; ring

end Montgomery.RationalMoment
