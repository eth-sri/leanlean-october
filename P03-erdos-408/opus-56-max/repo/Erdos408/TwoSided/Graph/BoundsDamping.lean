module

public import Erdos408.TwoSided.Graph.BoundsLists

/-!
# The absolute bound of a pattern pairing

The generic bound behind Lemma G2a of `blueprint/two_sided_correlation.md` §4.2: bounding every
factor of `patternPairing` absolutely, keeping each damping with its list sum.

* `sup_z z^M q₀^{z/2} < ∞`, so `#lists(n) q₀^{(ω(n) - Ms)₊/2} ≤ c^s` with `c = c(M, q₀)`.
* The auxiliary labels have mass exactly `1` (`sum_labelMass`, `Setup.lean`).
* Hence `‖patternPairing‖ ≤ |S| κ_K sup|g| (β^{2M} c²)^s` with `β = max 1 v₋⁻¹`.
-/

public section

namespace Erdos408.TwoSided.GraphBounds

open Finset

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- `‖D^{iζ}‖ ≤ 1` for a natural number `D`. -/
theorem norm_natCast_cpow_mul_I_le (D : ℕ) (ζ : ℝ) :
    ‖(D : ℂ) ^ ((ζ : ℂ) * Complex.I)‖ ≤ 1 := by
  rcases Nat.eq_zero_or_pos D with hD | hD
  · subst hD
    by_cases hζ : ζ * Complex.I = 0
    · rw [hζ, Complex.cpow_zero, norm_one]
    · rw [Nat.cast_zero, Complex.zero_cpow hζ, norm_zero]
      exact zero_le_one
  · rw [Complex.norm_natCast_cpow_of_pos hD]
    simp

/-- **The absolute pattern bound.** With `‖f‖ ≤ 1`, `‖g‖ ≤ L_g`, `‖K‖ ≤ κ_K`, `V_g ≥ v₋` and
`z^M q₀^{z/2} ≤ c q₀^{M/2}` (`M = J + 1`),
`‖patternPairing P q₀ C K ζ S f g‖ ≤ |S| κ_K L_g (β^{2M} c²)^s` with `β = max 1 v₋⁻¹`. The
target lists are bounded by all physical lists at `n + D`. -/
theorem norm_patternPairing_le (P : ι → Finset ℕ) {vlo : ℝ} (hvlo : 0 < vlo)
    (hV : ∀ g, vlo ≤ harmonicMass (P g)) {q₀ : ℝ} (hq₀ : 0 < q₀) (hq₀₁ : q₀ < 1) {J : ℕ}
    {c : ℝ} (hc : ∀ z : ℕ, (z : ℝ) ^ (J + 1) * Real.sqrt q₀ ^ z ≤ c * Real.sqrt q₀ ^ (J + 1))
    (hc1 : 1 ≤ c) (C : ι → Finset (Fin J))
    (K : (ι → Fin (J + 1) → ℕ) → (ι → Fin (J + 1) → ℕ) → (ι → Fin J → ℕ) → ℂ) {κK : ℝ}
    (hK : ∀ p p' a, ‖K p p' a‖ ≤ κK) (ζ : ℝ) (S : Finset ℕ) {f : ℕ → ℂ}
    (hf : ∀ n, ‖f n‖ ≤ 1) {g : ℕ → ℂ} {Lg : ℝ} (hg : ∀ n, ‖g n‖ ≤ Lg) :
    ‖patternPairing P q₀ C K ζ S f g‖ ≤
      #S * κK * Lg * ((max 1 vlo⁻¹) ^ (2 * (J + 1)) * c ^ 2) ^ Fintype.card ι := by
  set β := max 1 vlo⁻¹
  set s := Fintype.card ι
  set Λ : ℕ → ℝ := fun n => Real.sqrt q₀ ^ (groupPrimeCount P n - (J + 1) * s)
  set aux : (ι → Fin J → ℕ) → ℝ := fun a => ∏ h, ∏ i ∈ C h, (harmonicMass (P h) * a h i)⁻¹
  set B := (β ^ (2 * (J + 1))) ^ s with hB
  have hVpos : ∀ h, 0 < harmonicMass (P h) := by grind
  have hκ : 0 ≤ κK := (norm_nonneg _).trans (hK 0 0 0)
  have hLg : 0 ≤ Lg := (norm_nonneg _).trans (hg 0)
  have hc0 : 0 ≤ c := by linarith
  have hβ : 1 ≤ β := le_max_left _ _
  have hBnn : 0 ≤ B := by positivity
  have hΛ : ∀ n, 0 ≤ Λ n := fun n => pow_nonneg (Real.sqrt_nonneg _) _
  have haux : ∀ a, 0 ≤ aux a := fun a => prod_nonneg fun h _ => prod_nonneg fun i _ =>
    inv_nonneg.2 (mul_nonneg (hVpos h).le (Nat.cast_nonneg _))
  have hlist : ∀ n, (#(physicalLists P (J + 1) n) : ℝ) * Λ n ≤ c ^ s := fun n =>
    by
        set r := Real.sqrt q₀
        have hpos : 0 < ∏ _g : ι, r ^ (J + 1) := by positivity
        have h₁ : (#(physicalLists P (J + 1) n)) *
            r ^ (groupPrimeCount P n - (J + 1) * Fintype.card ι) * ∏ _g : ι, r ^ (J + 1) ≤
            c ^ Fintype.card ι * ∏ _g : ι, r ^ (J + 1) := by
          calc _
              ≤ _ := by
                rw [mul_assoc]
                exact mul_le_mul (by exact_mod_cast (by
                    calc #(physicalLists P (J + 1) n)
                        ≤ #(Fintype.piFinset fun g => Fintype.piFinset fun _ => (P g).filter (· ∣ n)) := by
                          refine card_le_card fun p hp => ?_
                          obtain ⟨hp, hdvd⟩ := mem_filter.1 hp
                          grind
                      _ = ∏ g, primeCount (P g) n ^ (J + 1) := by
                          simp [Fintype.card_piFinset, primeCount])) (by
                    rw [prod_const, card_univ, ← pow_mul, ← pow_add, prod_pow_eq_pow_sum]
                    exact pow_le_pow_of_le_one (Real.sqrt_pos.2 hq₀).le (((Real.sqrt_lt' one_pos).2 (by linarith)).le) (by unfold groupPrimeCount; omega)) (by positivity)
                  (prod_nonneg fun _ _ => by positivity)
            _ = _ :=
                prod_mul_distrib.symm
            _ ≤ _ :=
                prod_le_prod₀ (fun _ _ => by positivity) fun g _ => hc _
            _ = _ := by
                rw [prod_mul_distrib, prod_const, card_univ]
        nlinarith
  -- the mass of one edge
  unfold patternPairing
  refine (norm_sum_le _ _).trans ?_
  refine (sum_le_sum fun n _ => (norm_sum_le _ _).trans (sum_le_sum fun p _ =>
    (norm_sum_le _ _).trans (sum_le_sum fun a _ => (norm_sum_le _ _).trans
      (sum_le_sum fun p' _ => (show ∀ n p a p', ‖(∏ h, (harmonicMass (P h))⁻¹ ^ (J + 1) * (∏ i ∈ C h, (harmonicMass (P h) * a h i)⁻¹) * (harmonicMass (P h))⁻¹ ^ ((C h).card + 1) : ℝ) * starRingEnd ℂ (f n) * K p p' a * ((edgeProduct C p a) ^ (ζ * Complex.I)) * ((Λ n * Λ (n + edgeProduct C p a) : ℝ) : ℂ) * g (n + edgeProduct C p a)‖ ≤ B * aux a * κK * Lg * (Λ n * Λ (n + edgeProduct C p a)) by
          intro n p a p'
          obtain ⟨hm0, hm⟩ := (show ∀ a, 0 ≤ ∏ h, (harmonicMass (P h))⁻¹ ^ (J + 1) * (∏ i ∈ C h, (harmonicMass (P h) * a h i)⁻¹) * (harmonicMass (P h))⁻¹ ^ ((C h).card + 1) ∧ ∏ h, (harmonicMass (P h))⁻¹ ^ (J + 1) * (∏ i ∈ C h, (harmonicMass (P h) * a h i)⁻¹) * (harmonicMass (P h))⁻¹ ^ ((C h).card + 1) ≤ B * aux a by
              intro a
              have hinv : ∀ h, 0 ≤ (harmonicMass (P h))⁻¹ := fun h => inv_nonneg.2 (hVpos h).le
              have hβh : ∀ h, (harmonicMass (P h))⁻¹ ≤ β := fun h =>
                (inv_anti₀ hvlo (hV h)).trans (le_max_right _ _)
              rw [show ∏ h, (harmonicMass (P h))⁻¹ ^ (J + 1) * (∏ i ∈ C h, (harmonicMass (P h) * a h i)⁻¹) * (harmonicMass (P h))⁻¹ ^ ((C h).card + 1) = (∏ h, (harmonicMass (P h))⁻¹ ^ (J + 1) * (harmonicMass (P h))⁻¹ ^ ((C h).card + 1)) * aux a by
                  rw [← prod_mul_distrib]
                  ring]
              refine ⟨mul_nonneg (prod_nonneg fun h _ =>
                  mul_nonneg (pow_nonneg (hinv h) _) (pow_nonneg (hinv h) _)) (haux a),
                mul_le_mul_of_nonneg_right ?_ (haux a)⟩
              rw [hB, show (β ^ (2 * (J + 1))) ^ s = ∏ _h : ι, β ^ (2 * (J + 1)) by
                rw [prod_const, card_univ]]
              refine prod_le_prod₀ (fun h _ => mul_nonneg (pow_nonneg (hinv h) _)
                (pow_nonneg (hinv h) _)) fun h _ => ?_
              calc _
                  ≤ _ := mul_le_mul (pow_le_pow_left₀ (hinv h) (hβh h) _)
                    ((pow_le_pow_left₀ (hinv h) (hβh h) _).trans (pow_le_pow_right₀ hβ (show (C h).card + 1 ≤ J + 1 by
                        have := card_le_univ (C h)
                        rw [Fintype.card_fin] at this
                        omega)))
                    (pow_nonneg (hinv h) _) (pow_nonneg (by linarith) _)
                _ = β ^ (2 * (J + 1)) := by ring) a
          rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
            Complex.norm_conj, Real.norm_of_nonneg hm0, Real.norm_of_nonneg (mul_nonneg (hΛ n) (hΛ _))]
          have hBw : 0 ≤ B * aux a := by linarith
          calc _ ≤ _ :=
                mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul
                  (mul_le_mul hm (hf n) (norm_nonneg _) hBw) (hK p p' a) (norm_nonneg _)
                  (by positivity)) (norm_natCast_cpow_mul_I_le (edgeProduct C p a) ζ) (norm_nonneg _)
                  (by positivity)) (mul_nonneg (hΛ n) (hΛ (n + edgeProduct C p a)))) (hg _) (norm_nonneg _)
                  (by positivity)
            _ = _ := by ring) n p a p')))).trans ?_
  refine (sum_le_sum fun n _ => sum_le_sum fun p _ => sum_le_sum fun a _ =>
    (show ∀ n p a (T : Finset (ι → Fin (J + 1) → ℕ)), T ⊆ physicalLists P (J + 1) (n + edgeProduct C p a) → ∑ _p' ∈ T, B * aux a * κK * Lg * (Λ n * Λ (n + edgeProduct C p a)) ≤ κK * Lg * B * c ^ s * Λ n * aux a by
        intro n p a T hT
        rw [sum_const, nsmul_eq_mul]
        have h0 := mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hBnn (haux a)) hκ) hLg) (hΛ n)
        calc _
            = (#T) * Λ (n + edgeProduct C p a) * (B * aux a * κK * Lg * Λ n) := by ring
          _ ≤ _ :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_card hT) (hΛ (n + edgeProduct C p a))) h0
          _ ≤ c ^ s * (B * aux a * κK * Lg * Λ n) :=
              mul_le_mul_of_nonneg_right (hlist (n + edgeProduct C p a)) h0
          _ = κK * Lg * B * c ^ s * Λ n * aux a := by ring) n p a _ (filter_subset _ _)).trans ?_
  simp_rw [← mul_sum, show ∑ a ∈ auxLabels P C, aux a = 1 from sum_labelMass (fun h => (hVpos h).ne') C]
  simp only [sum_const, nsmul_eq_mul, mul_one]
  calc _
      ≤ ∑ _n ∈ S, c ^ s * (κK * Lg * B * c ^ s) := by
        refine sum_le_sum fun n _ => ?_
        calc _
            = _ := by ring
          _ ≤ _ :=
              mul_le_mul_of_nonneg_right (hlist n) (by positivity)
    _ = #S * κK * Lg * (β ^ (2 * (J + 1)) * c ^ 2) ^ s := by
        rw [sum_const, nsmul_eq_mul, hB, mul_pow, ← pow_mul, ← pow_mul]
        ring

