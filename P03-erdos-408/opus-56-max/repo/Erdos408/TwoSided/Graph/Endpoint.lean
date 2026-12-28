module

public import Erdos408.TwoSided.Graph.BoundsLists

/-!
# The physical endpoints at a dyad

S1 of `blueprint/two_sided_correlation.md` §4.1 (PD §6.2, (6.12)). For a dyad `X = 2^m` with
`√x ≤ X ≤ x²`, a frequency `ξ` and `M = J + 1` slots, with the damping
`h(n) = √q₀^{ω_P(n) - M s_P}` (ℕ subtraction, as in `patternPairing`) and `N_F = L`:

* `f_{X,ξ}(n) = conj(N_F⁻¹ F(n) (n/x)^{2πiξ} (X/n) h(n)) 1[n ∈ [X, 2X)]`;
* `g_X(n') = G(n') h(n') 1[n' ∈ [X, 3X)]`.

Lemma G1: eventually `|f| ≤ 1`, `‖f‖²_phys ≤ 2X` and `‖g‖²_phys ≤ X L^{2C₃}` with
`C₃ = max B₀ 0 + 1`. The clipped core makes PD's divisor moments unnecessary (X4). The list
counts are in `Graph/BoundsLists.lean`, and the crude form `|F| ≤ L` of U7 in `Setup.lean`.
-/

@[expose] public section

namespace Erdos408.TwoSided

open Filter

/-- The dyads `X = 2^m` with `√x ≤ X ≤ x²`. -/
noncomputable def dyads (x)  :=
  (Finset.range (⌊2 * Real.logb 2 x⌋₊ + 1)).filter fun m => √x ≤ 2 ^ m ∧ 2 ^ m ≤ x ^ 2

section
variable (X : ℝ)

/-- The source positions `S_X = [X, 2X)`. -/
noncomputable def dyadSource  :=
  Finset.Ico ⌈X⌉₊ ⌈2 * X⌉₊

/-- The target positions `S'_X = [X, 3X)`. -/
noncomputable def dyadTarget  :=
  Finset.Ico ⌈X⌉₊ ⌈3 * X⌉₊

end

/-- The damping `h(n) = √q₀^{ω_P(n) - M s_P}` of a physical endpoint, with ℕ subtraction as
in `patternPairing`. -/
noncomputable def physicalDamping (q₀) {ι : Type} [Fintype ι] (P : ι → Finset ℕ)
    (M n)  :=
  Real.sqrt q₀ ^ (groupPrimeCount P n - M * Fintype.card ι)

/-- The source endpoint `f_{X,ξ}(n) = conj(N_F⁻¹ F(n) (n/x)^{2πiξ} (X/n) h(n))` on `S_X`, with
`N_F = L`. -/
noncomputable def sourceEndpoint (x q₀) {ι } [Fintype ι] (P : ι → Finset ℕ)
    (J) (F : ℕ → ℝ) (X ξ) (n)  :=
  if n ∈ dyadSource X then
    starRingEnd ℂ (((Real.log x)⁻¹ * F n * (X / n) * physicalDamping q₀ P (J + 1) n : ℝ) *
      (n / x : ℝ) ^ ((2 * Real.pi * ξ : ℝ) * Complex.I))
  else 0

/-- The target endpoint `g_X(n') = G(n') h(n')` on `S'_X`. -/
noncomputable def targetEndpoint (q₀) {ι } [Fintype ι] (P : ι → Finset ℕ)
    (J) (G : ℕ → ℝ) (X) (n)  :=
  if n ∈ dyadTarget X then ((G n * physicalDamping q₀ P (J + 1) n : ℝ) : ℂ) else 0

/-- The positions of `S_X` lie in `[X, 2X)`. -/
theorem mem_dyadSource {X } {n } (hn : n ∈ dyadSource X) : X ≤ n ∧ n < 2 * X := by
  obtain ⟨h₁, h₂⟩ := Finset.mem_Ico.1 hn
  exact ⟨Nat.ceil_le.1 h₁, Nat.lt_ceil.1 h₂⟩

/-- `g_X` vanishes off `S'_X`. -/
theorem targetEndpoint_eq_zero (q₀ : ℝ) {ι } [Fintype ι] (P : ι → Finset ℕ) (J)
    (G) (X) {n } (hn : n ∉ dyadTarget X) : targetEndpoint q₀ P J G X n = 0 := by
  simp [targetEndpoint, hn]

/-- `‖g_X‖ ≤ L^{B₀}` for a clipped core: `0 ≤ G ≤ L^{B₀}` and `0 ≤ h ≤ 1`. -/
theorem norm_targetEndpoint_le {B₀ x q₀ : ℝ} (hx : 1 < x) (hq₀₁ : q₀ < 1) {ι }
    [Fintype ι] {P : ι → Finset ℕ} {G } (hG : CoreAdmissible B₀ x P G) (J)
    (X) (n) : ‖targetEndpoint q₀ P J G X n‖ ≤ Real.log x ^ B₀ := by
  have hL0 : 0 < Real.log x := Real.log_pos hx
  have hh0 : 0 ≤ physicalDamping q₀ P (J + 1) n := pow_nonneg (Real.sqrt_nonneg _) _
  unfold targetEndpoint
  split_ifs
  · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hG.2 n).1 hh0)]
    calc _ ≤ _ :=
          mul_le_mul (hG.2 n).2 (pow_le_one₀ (Real.sqrt_nonneg _) (Real.sqrt_le_one.2 hq₀₁.le)) hh0 (Real.rpow_nonneg hL0.le _)
      _ = _ := mul_one _
  · rw [norm_zero]
    positivity

/-- A dyad `X = 2^m` satisfies `√x ≤ X ≤ x²`. -/
theorem mem_dyads {x } {m } (hm : m ∈ dyads x) : √x ≤ 2 ^ m ∧ 2 ^ m ≤ x ^ 2 :=
  (Finset.mem_filter.1 hm).2

/-- Eventually there are at most `4L` dyads. -/
theorem eventually_card_dyads_le : ∀ᶠ x : ℝ in atTop, (dyads x).card ≤ 4 * Real.log x := by
  filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop 1] with x hL
  have hlog2 : (2 / 3 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  have hb : Real.logb 2 x ≤ 3 / 2 * Real.log x := by
    rw [Real.logb, div_le_iff₀ (by linarith)]
    nlinarith
  have h0 : 0 ≤ Real.logb 2 x := div_nonneg (by linarith) (by linarith)
  calc _ ≤ ((Finset.range (⌊2 * Real.logb 2 x⌋₊ + 1)).card : ℝ) := by
        exact_mod_cast Finset.card_filter_le _ _
    _ = ⌊2 * Real.logb 2 x⌋₊ + 1 := by simp
    _ ≤ 2 * Real.logb 2 x + 1 := by
        gcongr
        exact Nat.floor_le (by positivity)
    _ ≤ 4 * Real.log x := by linarith
