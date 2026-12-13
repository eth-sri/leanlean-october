module

public import Erdos821.Blueprint.Graph
public import Erdos821.Blueprint.Analytic

@[expose] public section
open Filter Topology
attribute [local instance] Classical.propDecidable

namespace Erdos821.GraphLemmas

section
variable (k : ℕ) (r : ℝ)

theorem tendsto_pow_mul_geometric (hr : ‖r‖ < 1) :
    Tendsto (fun n : ℕ => ((n : ℝ) ^ k * r ^ n)) atTop <| 𝓝 0 := by
  have hco :=
    summable_pow_mul_geometric_of_norm_lt_one k hr |>.tendsto_cofinite_zero
  rwa [Nat.cofinite_eq_atTop] at hco

theorem bounded_pow_mul_geometric (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ∃ C, ∀ n : ℕ, (n : ℝ) ^ k * r ^ n ≤ C := by
  have htend := tendsto_pow_mul_geometric k r <| by
    rw [Real.norm_eq_abs, abs_of_nonneg hr0]
    exact hr1
  have hbdd :=
    Metric.isBounded_range_of_tendsto _ htend
  rw [Metric.isBounded_range_iff] at hbdd
  obtain ⟨C, hC⟩ := hbdd
  refine ⟨C + ((0 : ℕ) : ℝ) ^ k * r ^ (0 : ℕ), ?_⟩
  intro n
  have hdist := hC n 0
  have hle : (n : ℝ) ^ k * r ^ n - ((0 : ℕ) : ℝ) ^ k * r ^ (0 : ℕ) ≤ C := le_trans (le_abs_self _) <| le_of_eq_of_le rfl hdist
  linarith

end

theorem sqrt_pow_eq (q : ℝ) (hq : 0 < q) (z : ℕ) :
    q ^ (((z : ℕ) : ℝ) / 2) = Real.sqrt q ^ z := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul <| le_of_lt hq]
  congr 1
  ring

theorem vinv_bound (v V : ℝ) (hv : 0 < v) (hV : v ≤ V) (t tMax : ℕ) (ht : t ≤ tMax) :
    V ^ (-(t : ℤ)) ≤ max 1 ((v⁻¹) ^ tMax) := by
  have hVpos := lt_of_lt_of_le hv hV
  have hVinv : V ^ (-(t : ℤ)) = ((V ^ t)⁻¹) := by
    rw [zpow_neg, zpow_natCast]
  have hvinv : ((V ^ t)⁻¹) ≤ ((v ^ t)⁻¹) := by
    rw [inv_le_inv₀ (pow_pos hVpos t) <| pow_pos hv t]
    exact pow_le_pow_left₀ (le_of_lt hv) hV t
  rw [show ((v ^ t)⁻¹) = (v⁻¹) ^ t by
    rw [inv_pow]] at hvinv
  rw [hVinv]
  -- now goal (V^t)⁻¹ ≤ max..., with hvinv : (V^t)⁻¹ ≤ (v⁻¹)^t
  have hmax : (v⁻¹) ^ t ≤ max 1 ((v⁻¹) ^ tMax) := by
    by_cases hge : 1 ≤ v⁻¹
    · have hmono :=
        pow_le_pow_right₀ hge ht
      bound
    · have hle1 : (v⁻¹) ^ t ≤ 1 := pow_le_one₀ (le_of_lt <| inv_pos.mpr hv) <| le_of_lt <| lt_of_not_ge hge
      bound
  exact le_trans hvinv hmax

theorem desc_le (z t tMax : ℕ) (ht : t ≤ tMax) :
    (z + t).descFactorial t ≤ (z + tMax) ^ tMax := by
  have h1 : (z + t).descFactorial t ≤ (z + t) ^ t :=
    Nat.descFactorial_le_pow _ _
  have h2 : (z + t) ^ t ≤ (z + tMax) ^ t := by
    apply Nat.pow_le_pow_left
    exact Nat.add_le_add_left ht z
  have h3 : (z + tMax) ^ t ≤ (z + tMax) ^ tMax := by
    by_cases hb : 1 ≤ z + tMax
    · exact Nat.pow_le_pow_right hb ht
    · simp_all
  omega

theorem bounded_shifted (tMax : ℕ) (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ∃ C, ∀ z : ℕ, ((z + tMax : ℕ) : ℝ) ^ tMax * r ^ z ≤ C := by
  choose C hC using fun m => bounded_pow_mul_geometric m r hr0 hr1
  refine ⟨∑ m ∈ Finset.range <| tMax + 1,
    ((tMax : ℝ) ^ (tMax - m) * (tMax.choose m : ℝ) * C m), ?_⟩
  intro z
  have hexpand : (((z + tMax : ℕ) : ℝ) ^ tMax) =
      ∑ m ∈ Finset.range <| tMax + 1,
        ((z : ℝ) ^ m * (tMax : ℝ) ^ (tMax - m) * (tMax.choose m : ℝ)) := by
    rw [Nat.cast_add, add_pow]
  rw [hexpand, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro m hm
  have hbound := hC m z
  have hnonneg : 0 ≤ (tMax : ℝ) ^ (tMax - m) * (tMax.choose m : ℝ) := by
    positivity
  nlinarith

end Erdos821.GraphLemmas

namespace Erdos821.Blueprint.Graph

theorem damped_factorial_bound (q v : ℝ) (hq : 0 < q) (hq' : q < 1) (hv : 0 < v)
    (tMax : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ (t z : ℕ) (V : ℝ), t ≤ tMax → v ≤ V →
      V ^ (-(t : ℤ)) * ((z + t).descFactorial t : ℝ) * q ^ ((z : ℝ) / 2) ≤ C := by
  -- r = sqrt q
  set r : ℝ := Real.sqrt q with hr_def
  have hr0 := Real.sqrt_nonneg q
  have hr1 : r < 1 := by
    have hlt : Real.sqrt q < Real.sqrt 1 :=
      Real.sqrt_lt_sqrt (le_of_lt hq) hq'
    rwa [Real.sqrt_one] at hlt
  have hr_pow :=
    Erdos821.GraphLemmas.sqrt_pow_eq q hq
  obtain ⟨C0, hC0⟩ := Erdos821.GraphLemmas.bounded_shifted tMax r hr0 hr1
  -- C_v for V part
  set Cv : ℝ := max 1 <| (v⁻¹) ^ tMax with hCv_def
  have hCv_ge : ∀ t : ℕ, t ≤ tMax → ∀ V : ℝ, v ≤ V → V ^ (-(t : ℤ)) ≤ Cv := by
    intro t ht V hV
    have hle := Erdos821.GraphLemmas.vinv_bound v V hv hV t tMax ht
    rw [hCv_def]
    exact hle
  -- C0 may not be positive; take max with 0? Actually terms nonnegative, so C0 ≥ 0?
  -- For safety, final C = max 1 (Cv * max 0 C0)? Simpler: C = max 1 (Cv * C0) with C0 possibly negative?
  -- Since C0 bounds nonnegative terms, C0 ≥ 0? Let's ensure final C > 0 and bounds.
  -- First, show C0 ≥ 0? Since term at z=0 is nonnegative and ≤ C0, C0 ≥ term ≥ 0.
  refine ⟨max 1 <| Cv * C0, lt_max_iff.mpr <| Or.inl one_pos, ?_⟩
  intro t z V ht hV
  have hVle := hCv_ge t ht V hV
  have hdescR : (((z + t).descFactorial t : ℕ) : ℝ) ≤ ((z + tMax : ℕ) : ℝ) ^ tMax := by
    exact_mod_cast (Erdos821.GraphLemmas.desc_le z t tMax ht)
  have hr_eq := hr_pow z
  have hshift := hC0 z
  -- nonnegativity
  have hVpow_pos : 0 < V ^ (-(t : ℤ)) := by
    rw [zpow_neg, zpow_natCast]
    exact inv_pos.mpr <| pow_pos (lt_of_lt_of_le hv hV) t
  have hdesc_nonneg : 0 ≤ (((z + t).descFactorial t : ℕ) : ℝ) := Nat.cast_nonneg _
  have hr_pow_nonneg := pow_nonneg hr0 z
  -- rewrite q^... to r^z
  rw [hr_eq]
  -- V^(-t) * desc * r^z = V^(-t) * (desc * r^z) ≤ Cv * C0 ≤ max...
  have hdesc_r_bound := le_trans (by
    apply mul_le_mul_of_nonneg_right hdescR hr_pow_nonneg) hshift
  exact le_of_eq_of_le
    (by ring)
    <| le_trans
      (mul_le_mul hVle hdesc_r_bound (mul_nonneg hdesc_nonneg hr_pow_nonneg) <| le_trans (by positivity : (0:ℝ) ≤ 1) <| le_max_left _ _)
      <| le_max_right _ _

end Erdos821.Blueprint.Graph
