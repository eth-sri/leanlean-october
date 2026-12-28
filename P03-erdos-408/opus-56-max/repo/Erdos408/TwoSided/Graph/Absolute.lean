module

public import Erdos408.TwoSided.Graph.BoundsDamping
public import Erdos408.TwoSided.Graph.Endpoint

/-!
# The absolute pattern bound

Lemma G2a of `blueprint/two_sided_correlation.md` §4.2: bounding every factor of a pattern
pairing absolutely, `|⟨f, 𝒜 g_X⟩| ≤ sup|K| · X L^{C_abs}`, with an exponent that may depend
on `J`. It is used only for the Mellin tail of S2, whose precision is chosen after `J`, so it
replaces WD Lemma 3.4. The generic bound is `GraphBounds.norm_patternPairing_le`
(`Graph/BoundsDamping.lean`).
-/

public section

namespace Erdos408.TwoSided

open Filter

/-- **Lemma G2a (absolute pattern bound).** For every `J` there is `C_abs` such that,
eventually, for groups as in (6.1), every pattern `C` with any kernel `|K| ≤ κ_K`, every
frequency `ζ`, every dyad `X = 2^m`, every `|f| ≤ 1` and every clipped core,
`|patternPairing P q₀ C K ζ S_X f g_X| ≤ κ_K X L^{C_abs}`. By
`GraphBounds.norm_patternPairing_le`, the pairing is at most
`|S_X| κ_K L^{B₀} (max(1, 1/v₋)^{2M} c²)^{s_P}` with `z^M q₀^{z/2} ≤ c q₀^{M/2}` for all
`z`, and `|S_X| ≤ L X`, `s_P ≤ 2C₀T`. -/
theorem exists_norm_patternPairing_le (q₀ c₀ C₀ vlo vhi B₀) (hq₀ : 0 < q₀)
    (hq₀₁ : q₀ < 1) (hvlo : 0 < vlo) (J) :
    ∃ Cabs : ℝ, ∀ᶠ x : ℝ in atTop,
      ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (P : ι → Finset ℕ) (big : Finset ι),
        GroupAdmissible c₀ C₀ vlo vhi x P big →
        ∀ (C : ι → Finset (Fin J))
          (K : (ι → Fin (J + 1) → ℕ) → (ι → Fin (J + 1) → ℕ) → (ι → Fin J → ℕ) → ℂ)
          (κK : ℝ), (∀ p p' a, ‖K p p' a‖ ≤ κK) →
        ∀ (G : ℕ → ℝ), CoreAdmissible B₀ x P G →
        ∀ m ∈ dyads x, ∀ (ζ : ℝ) (f : ℕ → ℂ), (∀ n, ‖f n‖ ≤ 1) →
          ‖patternPairing P q₀ C K ζ (dyadSource (2 ^ m)) f
              (targetEndpoint q₀ P J G (2 ^ m))‖ ≤
            κK * 2 ^ m * Real.log x ^ Cabs := by
  obtain ⟨c, hc1, hc⟩ := show ∃ c : ℝ, 1 ≤ c ∧ ∀ z : ℕ, (z : ℝ) ^ (J + 1) * Real.sqrt q₀ ^ z ≤ c * Real.sqrt q₀ ^ (J + 1) by
      have hs0 : 0 < Real.sqrt q₀ := Real.sqrt_pos.2 hq₀
      have hs1 : Real.sqrt q₀ < 1 := (Real.sqrt_lt' one_pos).2 (by linarith)
      obtain ⟨K, hK⟩ := (tendsto_pow_const_mul_const_pow_of_abs_lt_one (J + 1)
            (show |Real.sqrt q₀| < 1 by grind)).bddAbove_range
      refine ⟨max 1 (K / Real.sqrt q₀ ^ (J + 1)), le_max_left _ _, fun z => ?_⟩
      calc _ ≤ K := hK ⟨z, rfl⟩
        _ = _ := by field_simp
        _ ≤ _ :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_pos hs0 (J + 1)).le
  set K₁ := max 1 vlo⁻¹ ^ (2 * (J + 1)) * c ^ 2
  have hK₁ : 1 ≤ K₁ :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ (le_max_left _ _)) (one_le_pow₀ hc1)
  refine ⟨B₀ + 1 + 2 * C₀ * Real.log K₁, ?_⟩
  filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop 2, eventually_gt_atTop 1]
    with x hL2 hx1 ι _ _ P big hP C K κK hK G hG m _ ζ f hf
  set X : ℝ := 2 ^ m
  set L := Real.log x
  set T := Real.log L
  have hX1 : 1 ≤ X := one_le_pow₀ (by norm_num)
  have hL0 : 0 < L := by linarith
  have hκ : 0 ≤ κK := (norm_nonneg _).trans (hK 0 0 0)
  have h := GraphBounds.norm_patternPairing_le P hvlo (fun g => (hP.2.2.2.2.2.1 g).1) hq₀ hq₀₁
    hc hc1 C K hK ζ (dyadSource X) hf (norm_targetEndpoint_le hx1 hq₀₁ hG J X)
  -- `|S_X| ≤ X + 1 ≤ L X`
  have hs : Fintype.card ι ≤ 2 * C₀ * T := by
    have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ big)
    rw [Finset.card_univ] at h
    rw [← h]
    push_cast
    linarith [hP.2.2.1, hP.2.2.2.2.1]
  refine h.trans ?_
  have hLB : 0 ≤ L ^ B₀ := Real.rpow_nonneg hL0.le _
  calc _
      ≤ _ := by
        refine mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (show Finset.card (dyadSource X) ≤ L * X by
            unfold dyadSource
            rw [Nat.card_Ico, Nat.cast_sub (Nat.ceil_mono (by linarith))]
            have h₁ := Nat.ceil_lt_add_one (show 0 ≤ 2 * X by linarith)
            have h₂ := Nat.le_ceil X
            nlinarith) hκ) hLB)
          (show K₁ ^ Fintype.card ι ≤ L ^ (2 * C₀ * Real.log K₁) by
              rw [← Real.rpow_natCast]
              calc _ ≤ _ :=
                    Real.rpow_le_rpow_of_exponent_le hK₁ hs
                _ = L ^ (2 * C₀ * Real.log K₁) := by
                    rw [Real.rpow_def_of_pos (by linarith), Real.rpow_def_of_pos hL0]
                    congr 1
                    ring) (pow_nonneg (by linarith) _) ?_
        positivity
    _ = κK * X * L ^ (B₀ + 1 + 2 * C₀ * Real.log K₁) := by
        rw [Real.rpow_add hL0, Real.rpow_add hL0, Real.rpow_one]
        ring
