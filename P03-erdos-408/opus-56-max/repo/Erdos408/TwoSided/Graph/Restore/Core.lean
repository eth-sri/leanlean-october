module

public import Erdos408.Extraction.Allocation.Groups
public import Erdos408.TwoSided.Setup

/-!
# The centered core and the clipped core at the active primes

The pointwise facts about `F = 𝒲 (f_B - C_B)` and the clipped core `G` that Lemma G5 uses
(`blueprint/two_sided_correlation.md` §2), besides the crude U7 `|F(n)| ≤ L` of `Setup.lean`:

* the consequences of (6.1) used by G5;
* U8: eventually `F(p n) = F(n)` for every active prime `p`, which lies above the bands and
  below the slots;
* `G(p n) = G(n)` for every active prime `p`, since `G = G ∘ stripPrimes`.
-/

public section

namespace Erdos408.TwoSided.Restore

open Filter Finset

/-! ### The groups -/

/-- The consequences of (6.1) used by Lemma G5: disjoint groups of primes in
`[exp(L^{0.27}), exp(L^{0.46})]`, masses `V_g ≥ v₋`, and `s_P ≤ 2 C₀ T`. -/
lemma groupAdmissible_facts {c₀ C₀ vlo vhi x : ℝ} {ι } [Fintype ι] [DecidableEq ι]
    {P : ι → Finset ℕ} {big } (hL : 1 ≤ Real.log x)
    (h : GroupAdmissible c₀ C₀ vlo vhi x P big) :
    (∀ g h, g ≠ h → Disjoint (P g) (P h)) ∧
      (∀ g, ∀ p ∈ P g, p.Prime ∧ Real.exp (Real.log x ^ (0.27 : ℝ)) ≤ p ∧
        p ≤ Real.exp (Real.log x ^ (0.46 : ℝ))) ∧
      (∀ g, vlo ≤ harmonicMass (P g)) ∧
      Fintype.card ι ≤ 2 * C₀ * Real.log (Real.log x) := by
  obtain ⟨hdisj, -, hs₂, -, hb₂, hV, hSm, hBg, -⟩ := h
  have hexp : ∀ {a b : ℝ}, a ≤ b → Real.exp (Real.log x ^ a) ≤ Real.exp (Real.log x ^ b) :=
    fun hab => Real.exp_le_exp.2 (Real.rpow_le_rpow_of_exponent_le hL hab)
  refine ⟨hdisj, fun g p hp => ?_, fun g => (hV g).1, ?_⟩
  · by_cases hg : g ∈ big
    · obtain ⟨hpr, h₁, h₂⟩ := mem_primesIcc.1 (hBg g hg hp)
      exact ⟨hpr, (hexp (by norm_num)).trans h₁, h₂⟩
    · obtain ⟨hpr, h₁, h₂⟩ := mem_primesIcc.1 (hSm g hg hp)
      exact ⟨hpr, h₁, h₂.trans (hexp (by norm_num))⟩
  · have hcard : ((univ \ big).card : ℝ) + big.card = Fintype.card ι := by
      rw [← card_univ]
      exact_mod_cast card_sdiff_add_card_eq_card (subset_univ big)
    linarith

/-! ### U8 and the invariance of the clipped core -/

/-- **U8.** Eventually, for an active prime `p` and every `n`, `F(p n) = F(n)`: active
primes lie above the bands and below the slots. -/
theorem eventually_centeredCore_mul_prime (q c₀ C₀ vlo vhi alo ahi) (K₀) (CN c)
    (d) (hahi : ahi < 1 / 5) (hc : 0 < c) :
    ∀ᶠ x : ℝ in atTop,
      ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (P : ι → Finset ℕ) (big : Finset ι),
        GroupAdmissible c₀ C₀ vlo vhi x P big →
        ∀ (r : ℕ) (a : Fin r → ℝ) (u v : Fin (d + 1) → ℝ) (Bc : (Fin d → ℕ) → ℝ),
          InertAdmissible K₀ CN alo ahi x a → AdmissibleSlots c x u v →
          ∀ p ∈ Finset.univ.biUnion P, ∀ n : ℕ,
            centeredCore x q a u v Bc (p * n) = centeredCore x q a u v Bc n := by
  filter_upwards [show ∀ᶠ x : ℝ in atTop, 1 ≤ Real.log x ∧ 2 * Real.log x ^ (1 / 5 : ℝ) < Real.log x ^ (0.27 : ℝ) ∧ Real.exp (Real.log x ^ (0.46 : ℝ)) ≤ x ^ (c / Real.log (Real.log x) ^ 20) by
      have h₁ := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 0.07)).comp Real.tendsto_log_atTop
      have h₂ := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 0.14)).comp Real.tendsto_log_atTop
      filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop 3, h₁.eventually_gt_atTop 2,
        h₂.eventually_ge_atTop (50 ^ 20 / c), eventually_gt_atTop 0] with x hL h₁ h₂ hx0
      simp only [Function.comp_apply] at h₁ h₂
      set L := Real.log x
      have hL0 : 0 < L := by linarith
      refine ⟨by linarith, ?_, ?_⟩
      · calc _ < _ :=
              mul_lt_mul_of_pos_right h₁ (by positivity)
          _ = _ := by rw [← Real.rpow_add hL0]; norm_num
      · set T := Real.log L
        have hT0' : 0 < T := Real.log_pos (by linarith)
        -- `T ≤ 50 L^{0.02}`, so `T²⁰ L^{0.46} ≤ 50²⁰ L^{0.86} ≤ c L`
        have key : T ^ 20 * L ^ (0.46 : ℝ) ≤ c * L := by
          have hc' : 50 ^ 20 ≤ c * L ^ (0.14 : ℝ) := by
            rw [div_le_iff₀ hc] at h₂
            linarith
          calc _ ≤ _ :=
                mul_le_mul_of_nonneg_right (by
                    calc _ ≤ _ := pow_le_pow_left₀ hT0'.le (show T ≤ 50 * L ^ (0.02 : ℝ) by
                        have := Real.log_le_rpow_div hL0.le (by norm_num : (0 : ℝ) < 0.02)
                        calc T ≤ _ := this
                          _ = _ := by ring) 20
                      _ = 50 ^ 20 * L ^ (0.4 : ℝ) := by
                        rw [mul_pow, ← Real.rpow_mul_natCast hL0.le]
                        norm_num) (by positivity)
            _ ≤ c * L ^ (0.14 : ℝ) * L ^ (0.4 : ℝ) * L ^ (0.46 : ℝ) := by gcongr
            _ = c * L := by
                rw [mul_assoc, mul_assoc, ← Real.rpow_add hL0, ← Real.rpow_add hL0]
                norm_num
        rw [Real.rpow_def_of_pos hx0, Real.exp_le_exp, mul_div_assoc', le_div_iff₀ (pow_pos hT0' 20)]
        linarith, eventually_gt_atTop 1]
    with x ⟨hL, hband, hslot⟩ hx1 ι _ _ P big hadm r a u v Bc ha hu p hp n
  obtain ⟨-, hP, -, -⟩ := groupAdmissible_facts hL hadm
  obtain ⟨g, -, hpg⟩ := mem_biUnion.1 hp
  obtain ⟨hpr, hp₁, hp₂⟩ := hP g p hpg
  -- `p` is no band prime
  unfold centeredCore markedWeight
  rw [TypeII.slotCount_prime_mul u v Bc hpr (fun i =>
        hp₂.trans (hslot.trans (Real.rpow_le_rpow_of_exponent_le hx1.le (hu.1 i))))]
  simp_rw [TypeII.primeCount_prime_mul (fun q hq => TypeII.band_prime hq) hpr ((show ∀ i, p ∉ band x (a i) by
      intro i hpb
      unfold band at hpb
      obtain ⟨hpb, -⟩ := mem_filter.1 hpb
      have hai : Real.log x ^ a i ≤ Real.log x ^ (1 / 5 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hL (by linarith [(ha.2.1 i).2])
      have : Real.exp (Real.log x ^ (0.27 : ℝ)) ≤ Real.exp (2 * Real.log x ^ a i) := hp₁.trans ((Nat.le_floor_iff (Real.exp_pos _).le).1 (mem_Icc.1 hpb).2)
      rw [Real.exp_le_exp] at this
      linarith) _)]
