module

public import Erdos821.Blueprint.Graph
public import Erdos821.Blueprint.Analytic

public section

open Filter Topology

attribute [local instance] Classical.propDecidable

namespace Erdos821.GraphLemmas

theorem sqrt_pow_eq (q) (hq : 0 < q) (z) :
    q ^ (((z : ℕ) : ℝ) / 2) = Real.sqrt q ^ z := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hq)]
  congr 1
  ring

theorem vinv_bound (v V : ℝ) (hv : 0 < v) (hV : v ≤ V) (t tMax : ℕ) (ht : t ≤ tMax) :
    V ^ (-(t : ℤ)) ≤ max 1 (v⁻¹ ^ tMax) := by
  have hVpos : 0 < V := lt_of_lt_of_le hv hV
  have hle : v ^ t ≤ V ^ t := by gcongr
  have hvinv : (V ^ t)⁻¹ ≤ (v ^ t)⁻¹ := by
    gcongr
  rw [show (v ^ t)⁻¹ = v⁻¹ ^ t by simp] at hvinv
  rw [show V ^ (-(t : ℤ)) = (V ^ t)⁻¹ by simp]
  -- now goal (V^t)⁻¹ ≤ max..., with hvinv : (V^t)⁻¹ ≤ (v⁻¹)^t
  have hmax : v⁻¹ ^ t ≤ max 1 (v⁻¹ ^ tMax) := by
    by_cases hge : 1 ≤ v⁻¹
    · have hmono : v⁻¹ ^ t ≤ v⁻¹ ^ tMax :=
        pow_le_pow_right₀ hge ht
      grind
    · have hle1 : v⁻¹ ^ t ≤ 1 := pow_le_one₀ (by positivity) (le_of_lt (lt_of_not_ge hge))
      grind
  linarith

end Erdos821.GraphLemmas

namespace Erdos821.Blueprint.Graph

theorem damped_factorial_bound (q v) (hq : 0 < q) (hq' : q < 1) (hv : 0 < v)
    (tMax) : ∃ C : ℝ, 0 < C ∧ ∀ (t z : ℕ) (V : ℝ), t ≤ tMax → v ≤ V →
      V ^ (-(t : ℤ)) * (z + t).descFactorial t * q ^ ((z : ℝ) / 2) ≤ C := by
  -- r = sqrt q
  set r : ℝ := Real.sqrt q with hr_def
  have hr0 : 0 ≤ r := Real.sqrt_nonneg q
  obtain ⟨C0, hC0⟩ := show ∃ C, ∀ z : ℕ, ((z + tMax : ℕ) : ℝ) ^ tMax * r ^ z ≤ C by
      have hr1 : r < 1 := (by
            have hlt : Real.sqrt q < Real.sqrt 1 :=
              by gcongr
            grind)
      choose C hC using fun m => show ∃ C, ∀ n : ℕ, (n : ℝ) ^ m * r ^ n ≤ C by
          have htend := by
              have hsumm : Summable (fun n : ℕ => ((n : ℝ) ^ m * r ^ n)) :=
                summable_pow_mul_geometric_of_norm_lt_one m (by
                      rwa [Real.norm_eq_abs, abs_of_nonneg hr0])
              have hco : Tendsto (fun n : ℕ => ((n : ℝ) ^ m * r ^ n)) Filter.cofinite (𝓝 0) :=
                hsumm.tendsto_cofinite_zero
              rwa [Nat.cofinite_eq_atTop] at hco
          have hbdd := Metric.isBounded_range_of_tendsto _ htend
          rw [Metric.isBounded_range_iff] at hbdd
          obtain ⟨C, hC⟩ := hbdd
          refine ⟨C + (0 : ℕ) ^ m * r ^ 0, ?_⟩
          intro n
          have hle : n ^ m * r ^ n - (0 : ℕ) ^ m * r ^ 0 ≤ C := by
            calc _
                ≤ _ := le_abs_self _
              _ = _ := by
                  rw [Real.dist_eq]
              _ ≤ C := hC n 0
          linarith
      refine ⟨∑ m ∈ Finset.range (tMax + 1),
        tMax ^ (tMax - m) * tMax.choose m * C m, ?_⟩
      intro z
      rw [show ((z + tMax : ℕ) : ℝ) ^ tMax = ∑ m ∈ Finset.range (tMax + 1), (z : ℝ) ^ m * tMax ^ (tMax - m) * (tMax.choose m : ℝ) by rw [Nat.cast_add, add_pow], Finset.sum_mul]
      apply Finset.sum_le_sum
      intro m hm
      calc _
          = z ^ m * r ^ z * (tMax ^ (tMax - m) * tMax.choose m) := by ring
        _ ≤ _ :=
            mul_le_mul_of_nonneg_right (hC m z) (by positivity)
        _ = tMax ^ (tMax - m) * tMax.choose m * C m := by ring
  -- C_v for V part
  set Cv : ℝ := max 1 (v⁻¹ ^ tMax) with hCv_def
  refine ⟨max 1 (Cv * C0), lt_max_iff.mpr (Or.inl one_pos), ?_⟩
  intro t z V ht hV
  have hdesc_nat : (z + t).descFactorial t ≤ (z + tMax) ^ tMax :=
    by
        have h1 : (z + t).descFactorial t ≤ (z + t) ^ t :=
          Nat.descFactorial_le_pow _ _
        have h2 : (z + t) ^ t ≤ (z + tMax) ^ t := by
          gcongr
        have h3 : (z + tMax) ^ t ≤ (z + tMax) ^ tMax := by
          by_cases hb : 1 ≤ z + tMax
          · gcongr
          grind
        omega
  have hdescR : ((z + t).descFactorial t : ℕ) ≤ ((z + tMax : ℕ) : ℝ) ^ tMax := by
    exact_mod_cast hdesc_nat
  have hshift := hC0 z
  -- nonnegativity
  rw [(Erdos821.GraphLemmas.sqrt_pow_eq q hq) z]
  -- V^(-t) * desc * r^z = V^(-t) * (desc * r^z) ≤ Cv * C0 ≤ max...
  have hdesc_r : (((z + t).descFactorial t : ℕ) : ℝ) * r ^ z ≤ ((z + tMax : ℕ) : ℝ) ^ tMax * r ^ z := by
    gcongr
  calc _
      = _ := by ring
    _ ≤ _ := mul_le_mul ((show ∀ t : ℕ, t ≤ tMax → ∀ V : ℝ, v ≤ V → V ^ (-(t : ℤ)) ≤ Cv by grind [Erdos821.GraphLemmas.vinv_bound]) t ht V hV) (le_trans hdesc_r hshift) (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hr0 z)) (le_trans (by positivity) (le_max_left _ _))
    _ ≤ _ := le_max_right _ _
