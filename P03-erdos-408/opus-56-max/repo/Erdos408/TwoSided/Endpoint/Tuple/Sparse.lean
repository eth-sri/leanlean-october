module

public import Erdos408.TwoSided.Endpoint.Tuple.Box

/-!
# The ordinary and exceptional times of one box (tuple part)

S15–S18 of `blueprint/two_sided_correlation.md` §§6.3–6.6 for one box (PD (6.35)–(6.38)). On
an interval of times `L^E ≤ |τ| ≤ 2T₀ - 2`:

* where `|P_s(τ)| ≤ L^{-A_s}`, E7 with the mean value of `Q` (`boxMeanValue_le'`);
* elsewhere `τ` lies in a unit interval `[j, j + 1)` of the exceptional set `𝒥` of S16
  (rescaled by `min(1, v₋)/V`), with `#𝒥 ≤ exp(L^{0.95})`. There
  `|G|² ≤ (2/v₋)² (PNR/Y)² |N⁻¹ P_l|² |R⁻¹ R|² ≤ (2/v₋)² · 4 (4κ' L^{-A'})² s_j` by E9, and
  `∑_j s_j ≤ 9(1 + |κ'|) L^{2C_U + 4}` by E8.
-/

public section

namespace Erdos408.TwoSided.TupleHigh

open Filter Finset MeasureTheory

/-- `L^{-a}` squared is `L^{-2a}`. -/
theorem rpow_neg_sq {L a : ℝ} (hL : 0 ≤ L) : (L ^ (-a)) ^ 2 = L ^ (-(2 * a)) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hL]
  ring_nf

/-- A nonnegative continuous `f` on `(τ₁, τ₂] \ S`, covered by the unit intervals
`[j, j + 1)`, `j ∈ 𝒥`, on each of which `f ≤ b_j`: `∫ f ≤ ∑_{j ∈ 𝒥} b_j`. -/
theorem integral_sdiff_le_of_cover {f : ℝ → ℝ} (hf : Continuous f) (hf0 : ∀ t, 0 ≤ f t)
    {τ₁ τ₂ : ℝ} {S } (𝒥 : Finset ℤ) {b : ℤ → ℝ} (hb0 : ∀ j ∈ 𝒥, 0 ≤ b j)
    (hcover : Set.Ioc τ₁ τ₂ \ S ⊆ ⋃ j ∈ 𝒥, Set.Ioc τ₁ τ₂ ∩ Set.Ico (j : ℝ) (j + 1))
    (hpt : ∀ j ∈ 𝒥, ∀ t ∈ Set.Ioc τ₁ τ₂ ∩ Set.Ico (j : ℝ) (j + 1), f t ≤ b j) :
    ∫ t in Set.Ioc τ₁ τ₂ \ S, f t ≤ ∑ j ∈ 𝒥, b j := by
  have hint : IntegrableOn f (Set.Ioc τ₁ τ₂) :=
    hf.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hmeasA : ∀ j ∈ 𝒥, MeasurableSet (Set.Ioc τ₁ τ₂ ∩ Set.Ico j (j + 1)) :=
    by simp
  calc _
      ≤ _ :=
        setIntegral_mono_set (hint.mono_set (by simp)) (Filter.Eventually.of_forall hf0)
          (Filter.Eventually.of_forall hcover)
    _ = _ :=
        integral_biUnion_finset 𝒥 hmeasA (by
            intro j _ j' _ hjj'
            refine Set.disjoint_left.2 fun t ht ht' => hjj' ?_
            have h₁ : ⌊t⌋ = j := Int.floor_eq_iff.2 ⟨ht.2.1, ht.2.2⟩
            have h₂ : ⌊t⌋ = j' := Int.floor_eq_iff.2 ⟨ht'.2.1, ht'.2.2⟩
            omega) fun j _ => hint.mono_set Set.inter_subset_left
    _ ≤ _ := sum_le_sum (by
        intro j hj
        calc _
            ≤ _ :=
              setIntegral_mono_on (hint.mono_set Set.inter_subset_left)
                (integrableOn_const (measure_ne_top_of_subset Set.inter_subset_right
                  measure_Ico_lt_top.ne)) (hmeasA j hj) (hpt j hj)
          _ = volume.real (Set.Ioc τ₁ τ₂ ∩ Set.Ico j (j + 1)) * b j := by
              simp
          _ ≤ 1 * b j := by
              refine mul_le_mul_of_nonneg_right ?_ (hb0 j hj)
              calc _
                  ≤ _ :=
                    measureReal_mono Set.inter_subset_right measure_Ico_lt_top.ne
                _ = 1 := by simp
          _ = _ := one_mul _)

/-- `P ≥ 1` for `P ≥ e^{L^{0.27}}/2` and `L ≥ 1`. -/
theorem one_le_of_exp_div_two_le {x P } (hL : 1 ≤ Real.log x)
    (hP : Real.exp (Real.log x ^ (0.27 : ℝ)) / 2 ≤ P) : 1 ≤ P := by
  have h := Real.add_one_le_exp (Real.log x ^ (0.27 : ℝ))
  have : 1 ≤ Real.log x ^ (0.27 : ℝ) := Real.one_le_rpow hL (by norm_num)
  linarith

/-- **The exceptional times.** For the data of one box, under AP1, on a range of times with
`L^E ≤ |τ|`, `|τ| + 2 ≤ 2T₀`: if every time of `(τ₁, τ₂]` with `|P_s| > θ` lies in `[j, j + 1)`
for some `j ∈ 𝒥`, and `s_j` bound `|R⁻¹ R|²` on `[j, j + 1]` with
`∑ s_j ≤ 9(1 + |κ'|) L^{2C_U + 4}`, then the mean square of `G` over these times is at most
`(2/v₋)² · 4 (4κ' L^{-A'})² · 9(1 + |κ'|) L^{2C_U + 4}`. -/
theorem integral_exceptional_le {x Cm CU vlo Y P N R V lo hi } {sP uR } {k }
    {c } (hvlo : 0 < vlo) (hd : BoxData x Cm CU vlo Y P N R V lo hi sP uR k c)
    (hx : 0 < x) (hL : 1 ≤ Real.log x) (χ : DirichletCharacter ℂ k) {A' E κ' }
    (hAP1 : PrimeTwistBound x A' E Cm κ') {τ₁ τ₂ }
    (hrange : ∀ τ ∈ Set.Icc τ₁ τ₂, Real.log x ^ E ≤ |τ| ∧ |τ| ≤ x ^ 3) {θ }
    (𝒥 : Finset ℤ)
    (h𝒥 : ∀ t ∈ Set.Ioc τ₁ τ₂, θ < ‖∑ p ∈ sP, (P * V)⁻¹ *
      (p : ℂ) ^ (t * Complex.I)‖ → ⌊t⌋ ∈ 𝒥)
    (s : ℤ → ℝ) (hs₁ : ∀ j ∈ 𝒥, ∀ t ∈ Set.Icc (j : ℝ) (j + 1),
      ‖(R : ℂ)⁻¹ * ∑ u ∈ uR, c u * u ^ (t * Complex.I)‖ ^ 2 ≤ s j)
    (hs₂ : ∑ j ∈ 𝒥, s j ≤ 9 * (1 + |κ'|) * Real.log x ^ (2 * CU + 4)) :
    ∫ t in Set.Ioc τ₁ τ₂ \ {t | ‖∑ p ∈ sP, (((P * V)⁻¹ : ℝ) : ℂ) *
        p ^ (t * Complex.I)‖ ≤ θ},
      ‖boxPoly Y P V sP ((Ioc ⌊lo⌋₊ ⌊hi⌋₊).filter Nat.Prime) uR χ c t‖ ^ 2 ≤
      (2 / vlo) ^ 2 * 4 * (4 * κ' * Real.log x ^ (-A')) ^ 2 *
        (9 * (1 + |κ'|) * Real.log x ^ (2 * CU + 4)) := by
  have hs0 : ∀ j ∈ 𝒥, 0 ≤ s j := fun j hj =>
    le_trans (sq_nonneg _) (hs₁ j hj j ⟨le_rfl, by linarith⟩)
  refine (integral_sdiff_le_of_cover ((continuous_boxPoly (Y := Y) (P := P) (V := V)
        (spN := (Ioc ⌊lo⌋₊ ⌊hi⌋₊).filter Nat.Prime) (fun p hp => (hd.hsP p hp).1.pos)
        (fun p hp => (mem_filter.1 hp).2.pos)
        (fun u hu => by have := hd.huR hu; grind) χ c).norm.pow 2) (fun t => pow_nonneg (norm_nonneg _) 2) 𝒥
    (fun j hj => mul_nonneg (show 0 ≤ (2 / vlo) ^ 2 * 4 * (4 * κ' * Real.log x ^ (-A')) ^ 2 by positivity) (hs0 j hj)) ?_ ?_).trans ?_
  · intro t ht
    obtain ⟨htI, htθ⟩ := ht
    simp only [Set.mem_ofPred_eq, not_le] at htθ
    exact Set.mem_biUnion (x := ⌊t⌋) (h𝒥 t htI htθ)
      ⟨htI, Int.floor_le t, Int.lt_floor_add_one t⟩
  · intro j hj t ht
    obtain ⟨htE, htx⟩ := hrange t (Set.Ioc_subset_Icc_self ht.1)
    exact show ‖boxPoly Y P V sP ((Ioc ⌊lo⌋₊ ⌊hi⌋₊).filter Nat.Prime) uR χ c t‖ ^ 2 ≤ (2 / vlo) ^ 2 * 4 * (4 * κ' * Real.log x ^ (-A')) ^ 2 * s j by
        have hR := (hs₁ j hj t ⟨ht.2.1, ht.2.2.le⟩)
        have hP1 : 1 ≤ P := one_le_of_exp_div_two_le hL hd.hP₁
        have hY0 : 0 < Y := lt_of_lt_of_le (by positivity) hd.hY₁
        have hN0 := lt_of_lt_of_le (Real.exp_pos _) hd.hN₁
        have hR0 : 0 < R := lt_of_lt_of_le (Real.exp_pos _) hd.hR₁
        set B := 4 * κ' * Real.log x ^ (-A')
        set Pl := ∑ p ∈ (Ioc ⌊lo⌋₊ ⌊hi⌋₊).filter Nat.Prime, χ p * p ^ (t * Complex.I)
        set Rr := ∑ u ∈ uR, c u * u ^ (t * Complex.I)
        have hPl : ‖Pl‖ ≤ N * B := by
          have h := norm_primeTwistPoly_le hAP1 hd.hN₁ hd.hN₂ hd.hlo hd.hhi hd.hk₁ hd.hk₂ χ htE htx
          rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hN0.le] at h
          have : ‖Pl‖ = N * (N⁻¹ * ‖Pl‖) := by field_simp
          nlinarith
        have hs0 : 0 ≤ s j := by nlinarith
        have hR' : ‖Rr‖ ^ 2 ≤ R ^ 2 * s j := by
          rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hR0.le, mul_pow] at hR
          have : ‖Rr‖ ^ 2 = R ^ 2 * (R⁻¹ ^ 2 * ‖Rr‖ ^ 2) := by field_simp
          rw [this]
          gcongr
        have hPs := norm_smallPoly_le hP1 hvlo hd.hV hd.hsP t
        have hPNRY : P / Y * N * R ≤ 2 := by
          rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ hY0]
          linarith [hd.hPNR]
        have hPNRY0 : 0 ≤ P / Y * N * R := by positivity
        have h₂ : ‖Pl‖ ^ 2 ≤ (N * B) ^ 2 := by gcongr
        have h₃ : ‖Pl‖ ^ 2 * ‖Rr‖ ^ 2 ≤ (N * B) ^ 2 * (R ^ 2 * s j) :=
          by gcongr
        have h₄ : (P / Y) ^ 2 * ((N * B) ^ 2 * (R ^ 2 * s j)) = (P / Y * N * R) ^ 2 * (B ^ 2 * s j) := by
          ring
        rw [show ‖boxPoly Y P V sP ((Ioc ⌊lo⌋₊ ⌊hi⌋₊).filter Nat.Prime) uR χ c t‖ ^ 2 = ‖∑ p ∈ sP, (P * V)⁻¹ * (p : ℂ) ^ (t * Complex.I)‖ ^ 2 * ((P / Y) ^ 2 * (‖Pl‖ ^ 2 * ‖Rr‖ ^ 2)) by
            rw [boxPoly, norm_mul, norm_mul, norm_mul, Complex.norm_real,
              Real.norm_of_nonneg (by positivity)]
            ring]
        calc _
            ≤ (2 / vlo) ^ 2 * ((P / Y * N * R) ^ 2 * (B ^ 2 * s j)) := by
              rw [← h₄]
              exact mul_le_mul (by gcongr) (mul_le_mul_of_nonneg_left h₃ (by positivity)) (by positivity)
                (by positivity)
          _ ≤ _ :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (show (P / Y * N * R) ^ 2 ≤ 4 by nlinarith) (by positivity))
                (by positivity)
          _ = (2 / vlo) ^ 2 * 4 * B ^ 2 * s j := by ring
  · rw [← mul_sum]
    gcongr
