module

public import Erdos821.P1.PrimeProgressions
public import Erdos821.P1.Mertens
public import Erdos821.P1.LargeSieve
public import Erdos821.Classical.DirichletMean
public import Erdos821.Classical.FourierSeparation
public import Erdos821.Classical.DerivativeTests
public import Erdos821.Classical.DivisorMoments
public import Erdos821.Classical.HarmonicCharacters

public section

/-- §1 classical inputs, assembled from the eight proved fields. -/
theorem Erdos821.Blueprint.classical_inputs : Erdos821.Blueprint.ClassicalInputs :=
  ⟨Erdos821.P1.prime_progressions_proof, Erdos821.P1.mertens_proof, Erdos821.Blueprint.HarmonicCharacters_proof,
        by
            intro k
            let D : ℕ := 2 ^ k
            let c : ℝ := 1 + (Real.log 2)⁻¹
            have hlog2 : 0 < Real.log 2 := by positivity
            have hc : 0 < c := by positivity
            refine ⟨(D : ℝ), c ^ D, by positivity, ?_⟩
            intro Y hY
            let N : ℕ := ⌊Y⌋₊
            have hN : 1 ≤ N :=
              (Nat.le_floor_iff (le_trans (by norm_num) hY)).2 (by exact_mod_cast hY)
            have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
            have hNY : (N : ℝ) ≤ Y := Nat.floor_le (le_trans (by norm_num) hY)
            have hN2Y : (N : ℝ) ≤ 2 * Y := by nlinarith
            have hlogY : Real.log (N : ℝ) ≤ Real.log (2 * Y) :=
              by gcongr
            have hlog2Y : Real.log 2 ≤ Real.log (2 * Y) :=
              Real.log_le_log (by norm_num) (by linarith)
            have hlogpos : 0 < Real.log (2 * Y) :=
              by linarith
            have hharm : (harmonic N : ℝ) ≤ c * Real.log (2 * Y) := by
              calc
                (harmonic N : ℝ) ≤ 1 + Real.log (N : ℝ) := harmonic_le_one_add_log N
                _ ≤ 1 + Real.log (2 * Y) := by linarith
                _ ≤ c * Real.log (2 * Y) := by
                  have hprod : 1 ≤ (Real.log 2)⁻¹ * Real.log (2 * Y) := by
                    calc
                      1 = (Real.log 2)⁻¹ * Real.log 2 := by grind
                      _ ≤ _ :=
                        mul_le_mul_of_nonneg_left hlog2Y (inv_nonneg.mpr hlog2.le)
                  linarith
            have hrecBound :
                ∑ n ∈ Finset.Icc 1 N, (n.divisors.card : ℝ) ^ k / n ≤
                  c ^ D * Real.log (2 * Y) ^ (D : ℝ) := by
              calc
                _ ≤ _ := by
                    calc
                      _ ≤ _ := by
                        apply Finset.sum_le_sum
                        intro n hn
                        have hmaj : (n.divisors.card : ℝ) ^ k ≤
                            OAI.LargePrimeGaps.divisorMultiplicity D n := by
                          exact_mod_cast Erdos821.Classical.divisorMultiplicity_pow_lower k n (by grind)
                        gcongr
                      _ ≤ _ :=
                        OAI.LargePrimeGaps.sum_divisorMultiplicity_reciprocal_le D N
                _ ≤ (c * Real.log (2 * Y)) ^ D := by
                  have hHnonneg : (0 : ℝ) ≤ (harmonic N : ℝ) := by
                    rw [harmonic_eq_sum_Icc]
                    positivity
                  gcongr
                _ = c ^ D * Real.log (2 * Y) ^ D := by ring
                _ = c ^ D * Real.log (2 * Y) ^ (D : ℝ) := by simp
            have hunweighted :
                ∑ n ∈ Finset.Icc 1 N, (n.divisors.card : ℝ) ^ k ≤
                  Y * ∑ n ∈ Finset.Icc 1 N, (n.divisors.card : ℝ) ^ k / n := by
              calc
                _ ≤ _ := by
                  apply Finset.sum_le_sum
                  intro n hn
                  have hnI := Finset.mem_Icc.mp hn
                  have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
                  calc
                    _ =
                        _ := show (n.divisors.card : ℝ) ^ k = (n.divisors.card : ℝ) ^ k / n * n by grind
                    _ ≤ (n.divisors.card : ℝ) ^ k / n * Y :=
                      mul_le_mul_of_nonneg_left ((Nat.cast_le.mpr hnI.2).trans hNY)
                        (div_nonneg (by positivity) hnpos.le)
                    _ = Y * ((n.divisors.card : ℝ) ^ k / n) := by ring
                _ = Y * ∑ n ∈ Finset.Icc 1 N, (n.divisors.card : ℝ) ^ k / n := by
                  rw [Finset.mul_sum]
            refine ⟨?_, ?_⟩
            · omega
            nlinarith,
        Erdos821.Classical.blueprint_meanSquares,
        Erdos821.P1.multiplicative_large_sieve_proof,
        Erdos821.Blueprint.DerivativeTests_proof,
        Erdos821.Classical.blueprint_lem_fourier_separation⟩
