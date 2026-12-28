module

public import PottsDiscontinuity.Bethe.Theorem23Bootstrap
public import PottsDiscontinuity.Bethe.Theorem23Spacing

/-! # Strict quantitative gap improvement at Bethe solutions -/

@[expose] public section

open Set

namespace PottsDiscontinuity.Bethe

theorem one_le_rootGapMultiplicity {N n : ℕ} (hs : 2 * n ≤ N) (j : Fin (n + 1)) :
    1 ≤ rootGapMultiplicity N n hs j := by
  unfold rootGapMultiplicity
  split_ifs
  · exact_mod_cast (by omega)
  rfl

/-- A fixed outer mesh region has no Bethe solution on its gap boundaries
for large sizes. The additional inequalities on `c,D` make the limiting
explicit configuration lie strictly between the same boundaries. -/
theorem exists_uniform_strict_gap_bootstrap (r : ℕ) {Δ₀ : ℝ} (hΔ₀ : Δ₀ < -1) :
    ∃ c D K : ℝ, 0 < c ∧ c ≤ Real.pi ∧
      8 * Real.pi * (2 * r + 1) < D ∧ 0 < K ∧
      ∃ N₀ : ℕ, 0 < N₀ ∧ ∀ (Δ : ℝ) (hΔ : Δ ≤ Δ₀), ∀ (N k : ℕ),
      N₀ ≤ N → N = 2 * ((k + 1) + r) →
      ∀ (p : Fin (k + 1) → ℝ) (hp : p ∈ S_n (k + 1)) (hs : 2 * (k + 1) ≤ N),
      DiscreteBetheEquation Δ N (k + 1) p →
      (∀ j : Fin (k + 2), rootPartitionPoint (k + 1) p (by omega) j.succ -
        rootPartitionPoint (k + 1) p (by omega) j.castSucc ≤ D / N) →
      densityNorm Δ (lt_of_le_of_lt hΔ hΔ₀)
        (fun x => rootStepDensity N (k + 1) p hp (by omega) hs x - rho Δ x)
        (rootStepDensity_error_bddAbove (lt_of_le_of_lt hΔ hΔ₀) p hp (by omega) hs) ≤ K / N ∧
      ∀ j : Fin (k + 2), rootPartitionPoint (k + 1) p (by omega) j.succ -
        rootPartitionPoint (k + 1) p (by omega) j.castSucc ∈ Ioo (c / N) (D / N) := by
  obtain ⟨mρ, hmρ, hρ⟩ := rho_uniform_lower_bound hΔ₀
  obtain ⟨mXi, hmXi, hXi⟩ := exists_uniform_Xi_lower_bound hΔ₀
  obtain ⟨M, hM⟩ := rho_uniform_upper_bound hΔ₀
  have hMpos : 0 < M := (rho_pos hΔ₀ 0).trans_le (by grind)
  let B := M + 1 / mXi
  have hB : 0 < B := by positivity
  let c := min Real.pi (1 / (2 * B))
  let D := 4 * (2 * r + 1) / mρ + 8 * Real.pi * (2 * r + 1)
  have hD : 0 < D := by positivity
  obtain ⟨K, hK, hestimate⟩ := exists_uniform_density_bound_of_Bethe_mesh r hΔ₀ D hD.le
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (max K (2 * K / (mρ * mXi)))
  have hN₀pos : (0 : ℝ) < N₀ := by grind
  have hN₀nat : 0 < N₀ := by exact_mod_cast hN₀pos
  refine ⟨c, D, K, by positivity, min_le_left _ _, by
      have hpos : 0 < 4 * (2 * r + 1) / mρ := by positivity
      linarith, hK, N₀, hN₀nat,
    fun Δ hΔ N k hlarge hcount p hp hs hBE hmesh => ?_⟩
  let hb := rootStepDensity_error_bddAbove (hΔ.trans_lt hΔ₀) p hp (by omega) hs
  have herr := hestimate Δ hΔ N k hcount p hp hs hBE hmesh
  have hNc : (0 : ℝ) < N := by exact_mod_cast (hN₀nat.trans_le hlarge)
  have hcast : (N₀ : ℝ) ≤ N := by exact_mod_cast hlarge
  have hKN : K < N := by grind
  refine ⟨herr, fun j => ⟨?_, ?_⟩⟩
  · calc
      c / N < (1 / B) / N := div_lt_div_of_pos_right (by
        have hcB : c ≤ 1 / (2 * B) := min_le_right _ _
        have hhalf : 1 / (2 * B) < 1 / B := by
          apply one_div_lt_one_div_of_lt hB
          linarith
        linarith) hNc
      _ = 1 / (N * B) := by ring
      _ ≤ _ := (div_le_div_of_nonneg_right (one_le_rootGapMultiplicity hs j) (mul_pos hNc hB).le).trans (rootPartition_gap_lower_of_densityNorm hΔ₀ hΔ p hp (by omega) hs
        hmXi hXi hb (herr.trans ((div_le_one hNc).2 hKN.le)) hM hB j)
  · have hmass := rootGapMultiplicity_le_offset hs hcount j
    calc
      _ ≤ 2 * rootGapMultiplicity N _ hs j / (mρ * N) := rootPartition_gap_upper_of_norm_le hΔ₀ hΔ p hp (by omega) hs
        hmXi hXi mρ hmρ hρ hb herr (by
        apply (div_le_iff₀ (mul_pos hNc hmXi)).2
        have ht : 2 * K / (mρ * mXi) < N :=
          by grind
        have ht' := (div_lt_iff₀ (mul_pos hmρ hmXi)).mp ht
        linarith) j
      _ ≤ 2 * (2 * r + 1) / (mρ * N) :=
        by gcongr
      _ = (2 * (2 * r + 1) / mρ) / N := by ring
      _ < D / N := div_lt_div_of_pos_right (by
        have hpi : 0 < 8 * Real.pi * (2 * r + 1) := by positivity
        grind) hNc

end PottsDiscontinuity.Bethe
