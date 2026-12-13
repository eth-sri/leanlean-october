module
public import DensityEnergyGM.DifferenceLevelCount
public import TraceAlternatives.UniversalSquareLevelCount

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
open Finset GuthMaynard.NativeMoment
namespace Montgomery.RationalMoment

theorem universal_difference_cell_level_count (ε : ℝ) (hε : 0 < ε) :
    ∃ C D : ℝ, 0 < C ∧ 0 < D ∧
      ∀ (M : ℕ) (T : ℝ) (a : ℕ → ℂ) (W : Finset ℝ),
        0 < M → 2 ≤ T → (M : ℝ) ^ 2 ≤ T →
        (∀ n ∈ Ioc M (2 * M), ‖a n‖ ≤ 1) → InBaseInterval T W →
        ∃ p : ℤ → ℝ × ℝ,
          (∀ j ∈ differenceFloorSupport W,
            p j ∈ differenceOrdinatePairs W ∧ differenceFloor (p j) = j ∧
              ∀ q ∈ differenceOrdinatePairs W, differenceFloor q = j →
                ‖dirichletPoly M a (q.1 - q.2)‖ ≤
                  ‖dirichletPoly M a ((p j).1 - (p j).2)‖) ∧
          ∀ U : ℝ, 0 < U → D*(2*T)^ε*(M:ℝ)^6 ≤ U^8 →
            (((differenceFloorSupport W).filter fun j =>
                U ≤ ‖dirichletPoly M a ((p j).1 - (p j).2)‖).card : ℝ) ≤
              C * (2 * T) ^ ε *
                ((M : ℝ) ^ 4 * U ^ (-4 : ℝ) +
                  (2*T)^(2/3:ℝ)*(M : ℝ) ^ (16 / 3 : ℝ) * U ^ (-8 : ℝ) +
                  (2*T)^(3/5:ℝ)*(M : ℝ) ^ (72 / 5 : ℝ) * U ^ (-96/5 : ℝ)) := by
  classical
  obtain ⟨C₀, D, hC₀, hD, hJ⟩ := universal_square_level_count ε hε
  refine ⟨3 * C₀, D, by positivity, hD, fun M T a W hM hT hMT ha hBase => ?_⟩
  obtain ⟨p, hrep⟩ := exists_difference_peak_representatives W (fun t => ‖dirichletPoly M a t‖)
  refine ⟨p, hrep, fun U hU hCut => ?_⟩
  exact (difference_cell_level_count_of hBase hrep fun Y hSepY hBaseY hLargeY =>
    hJ M (2 * T) U (phaseShiftCoeffs (-T) a) Y hM (by linarith) (by linarith) hU hCut
      (fun n hn => by rw [norm_phaseShiftCoeffs]; exact ha n hn) hSepY hBaseY hLargeY).trans_eq (by ring)

end Montgomery.RationalMoment
