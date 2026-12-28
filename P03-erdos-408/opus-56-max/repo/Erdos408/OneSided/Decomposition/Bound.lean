module

public import Erdos408.OneSided.Decomposition.Collision

/-!
# The decomposition at one `x`

For coprime label products the raw equations are `t = b - a` (Lemma 1.3), so the pair error
is the coprime-pair error of the lift. Then
`Q_Y - Q_Y^maj - ∑_k 2^{-k} ⟨f, 𝒯 f⟩_{2^k}` is the shared-label part plus the pad-collision
part. With `|E(a, b)| ≤ B` for `a, b ∈ (Y, 4Y)`, `∏V_i⁻² η(a/Y) η(b/Y) ≤ 16 Y² μ(p) μ(p')`,
and the collision probabilities, it is at most `16 Y² B (K² + (KJ)² + 2KJ) ε`.
-/

public section

namespace Erdos408.OneSided

open Finset Real

variable {K : ℕ}

/-! ### Lemma 1.3 -/

open scoped Classical in
/-- **Lemma 1.3.** For coprime `a, b ∈ (0, 4Y)` and `mn, rs ≥ 2`,
`[∃ h ≥ 1 : mn - 1 = ah, rs - 1 = bh] = ψ(t/Y) [t = b - a]` with `t = bmn - ars`. -/
theorem ite_exists_eq {a b m n r s } (hab : Nat.Coprime a b) (ha : 0 < a) {Y : ℝ}
    (hY : 0 < Y) (ha4 : (a : ℝ) < 4 * Y) (hb4 : (b : ℝ) < 4 * Y) (hmn : 2 ≤ m * n)
    (hrs : 2 ≤ r * s) :
    (if ∃ h, 1 ≤ h ∧ m * n - 1 = a * h ∧ r * s - 1 = b * h then 1 else 0) =
      (plateau ((b * m * n - a * r * s : ℤ) / Y) : ℂ) *
        if b * m * n - a * r * s = (b : ℤ) - a then 1 else 0 := by
  obtain ⟨u, hu⟩ := Nat.exists_eq_add_of_le (show 1 ≤ m * n by omega)
  obtain ⟨v, hv⟩ := Nat.exists_eq_add_of_le (show 1 ≤ r * s by omega)
  have hiff : (∃ h, 1 ≤ h ∧ m * n - 1 = a * h ∧ r * s - 1 = b * h) ↔
      (b * m * n - a * r * s : ℤ) = (b : ℤ) - a := by
    rw [show (b * m * n - a * r * s : ℤ) = b * u - a * v + b - a by
        have hu' : (m * n : ℤ) = 1 + u := by exact_mod_cast hu
        have hv' : (r * s : ℤ) = 1 + v := by exact_mod_cast hv
        grind, hu, hv, Nat.add_sub_cancel_left, Nat.add_sub_cancel_left]
    constructor
    · rintro ⟨h, -, rfl, rfl⟩
      push_cast
      ring
    · intro heq
      obtain ⟨h, rfl⟩ := hab.dvd_of_dvd_mul_left ⟨v, show b * u = a * v by omega⟩
      refine ⟨h, ?_, rfl, ?_⟩
      · grind
      · have : a * (b * h) = a * v := by grind
        exact (Nat.eq_of_mul_eq_mul_left ha this).symm
  by_cases heq : b * m * n - a * r * s = (b : ℤ) - a
  · rw [ite_eq_left (hiff.2 heq), ite_eq_left heq, mul_one, heq]
    -- `|b - a| < 4Y`, so the plateau is one
    have hψ : plateau (((b : ℤ) - a : ℤ) / Y) = 1 := by
      unfold plateau
      refine smoothTransition.one_of_one_le ?_
      have : |((b : ℤ) - a : ℤ) / Y| ≤ 4 := by
        rw [abs_div, abs_of_pos hY, div_le_iff₀ hY, abs_le]
        push_cast
        grind
      linarith
    rw [hψ, Complex.ofReal_one]
  grind

/-! ### The bound at one `x` -/

/-- `μ(p) = (∏ p_i)⁻¹ ∏V_i⁻¹`. -/
theorem labelWeight_eq (x) (d : Data K) (p : Fin K → ℕ) :
    labelWeight x d p = ((∏ i, p i : ℕ) : ℝ)⁻¹ * (d.bandMass x)⁻¹ := by
  simp [labelWeight, Data.bandMass, prod_mul_distrib, prod_inv_distrib]
  ring

/-- `η(b/Y) ≤ 4Y/b`. -/
theorem dyadicBump_le_div {Y } (hY : 0 < Y) (b : ℕ) :
    dyadicBump (b / Y) ≤ 4 * Y / b := by
  by_cases hη : dyadicBump (b / Y) = 0
  · rw [hη]
    positivity
  obtain ⟨h₁, h₂⟩ := lt_of_dyadicBump_ne_zero hη
  have hb : (0 : ℝ) < b := by
    grind
  rw [div_lt_iff₀ hY] at h₂
  rw [le_div_iff₀ hb]
  linarith [mul_le_mul_of_nonneg_right (dyadicBump_le_one (b / Y)) hb.le]

open scoped Classical in
/-- **The decomposition at one `x`.** With `|E(a, b)| ≤ B` for label products
`a, b ∈ (Y, 4Y)`, atoms at most `ε`, and every pad product below `2^{N + 1}`,
`|Q_Y - Q_Y^maj - ∑_{k ≤ N} 2^{-k} ⟨f, 𝒯 f⟩_{2^k}| ≤ 16 Y² B (K² + (KJ)² + 2KJ) ε`. -/
theorem norm_square_decomposition_le (q A₀) {C CX alo ahi g x : ℝ} {d : Data K}
    (hd : Admissible C CX alo ahi g x d)
    (hdisj : ∀ i j, i ≠ j → Disjoint (band x (d.a i)) (band x (d.a j)))
    (hrough : ∀ i, ∀ r ∈ band x (d.a i), ∀ m : ℕ, m ≠ 0 → IsRough x m → ¬ r ∣ m)
    (hHm : 2 ≤ d.Hm) (hHn : 1 ≤ d.Hn) (hV : ∀ i, 0 < harmonicMass (band x (d.a i)))
    {Y : ℝ} (hY : 1 ≤ Y) (hYW : ∀ p ∈ d.labels x, Y < (∏ i, p i : ℕ) → 5 * Y ≤ roughLevel x)
    {N : ℕ} (hN : ∀ z ∈ padSet x d (padCount x), ∏ c, z c < 2 ^ (N + 1)) {ε }
    (hε0 : 0 ≤ ε)
    (hε : ∀ i, ∀ y ∈ band x (d.a i), 1 / ((y : ℝ) * harmonicMass (band x (d.a i))) ≤ ε)
    {B } (hB0 : 0 ≤ B)
    (hB : ∀ p ∈ d.labels x, ∀ p' ∈ d.labels x, Y < ∏ i, p i → Y < ∏ i, p' i →
      ∏ i, p i < 4 * Y → ∏ i, p' i < 4 * Y →
      ‖pairError A₀ x d Y (∏ i, p i) (∏ i, p' i)‖ ≤ B) :
    ‖cauchySquare x d Y - majorSquare A₀ x d Y -
        ∑ k ∈ range (N + 1), (2 ^ k)⁻¹ * rowPairing q A₀ x d Y (2 ^ k)‖ ≤
      16 * Y ^ 2 * B * (K ^ 2 + ((K * padCount x : ℕ) ^ 2 +
        2 * (K * padCount x : ℕ))) * ε := by
  have hV' : 0 < d.bandMass x := prod_pos fun i _ => hV i
  have hY0 : 0 < Y := by linarith
  set c : ℝ := ((K * padCount x : ℕ) : ℝ) ^ 2 + 2 * (K * padCount x : ℕ)
  set bad : (Fin K → ℕ) → (Fin K → ℕ) → ℝ := fun p p' =>
    ∑ z ∈ padSet x d (padCount x), if GoodPads p p' z then 0 else padWeight x d z
  have hw0 : ∀ p, 0 ≤ labelWeight x d p := fun p =>
    prod_nonneg fun i _ => one_div_mul_harmonicMass_nonneg (hV i) _
  have hμ0 : ∀ z : Fin K × Fin (padCount x) → ℕ, 0 ≤ padWeight x d z := fun z =>
    prod_nonneg fun c _ => one_div_mul_harmonicMass_nonneg (hV c.1) _
  have hbad0 : ∀ p p', 0 ≤ bad p p' := fun p p' =>
    sum_nonneg fun z _ => by grind
  -- the good pads have mass `1 - bad`
  have hgood : ∀ p p', ∑ z ∈ padSet x d (padCount x),
      (if GoodPads p p' z then padWeight x d z else 0) = 1 - bad p p' := by
    intro p p'
    rw [← show ∑ z ∈ padSet x d (padCount x), padWeight x d z = 1 from sum_piFinset_prod_eq_one (S := fun c : Fin K × Fin (padCount x) => band x (d.a c.1))
            (w := fun c y => 1 / ((y : ℝ) * harmonicMass (band x (d.a c.1))))
            fun c => sum_one_div_mul_harmonicMass (hV c.1), eq_sub_iff_add_eq, ← sum_add_distrib]
    grind
  -- one pair of label tuples
  rw [cauchySquare_sub_majorSquare, ← show ∑ a ∈ liftIndex x d, liftTerm A₀ x d Y a = ∑ k ∈ range (N + 1), ((2 : ℂ) ^ k)⁻¹ * rowPairing q A₀ x d Y (2 ^ k) by
      rw [← sum_fiberwise_of_maps_to (by
          intro a ha
          simp only [liftIndex, mem_filter, mem_product] at ha
          have hz := ha.1.2.1
          exact mem_range.2 ((Nat.log_lt_iff_lt_pow (by norm_num) ((prod_pos fun c _ => (mem_filter.1 (mem_band_of_mem_padSet hz c)).2.pos).ne')).2 (hN _ hz)))]
      grind [sum_liftTerm_dyad_eq], sum_liftTerm_eq_sum_labels, ← mul_sub, ← sum_sub_distrib]
  simp_rw [← sum_sub_distrib]
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  calc _
      ≤ ∑ p ∈ d.labels x, ∑ p' ∈ d.labels x, 16 * Y ^ 2 * B *
          (labelWeight x d p * labelWeight x d p') *
          (bad p p' + if Unshared p p' then 0 else 1) := by
        refine (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (sum_le_sum fun p _ =>
          norm_sum_le _ _)) (by positivity)).trans ?_
        rw [mul_sum]
        refine sum_le_sum fun p hp => ?_
        rw [mul_sum]
        exact sum_le_sum fun p' hp' => (show ∀ p ∈ d.labels x, ∀ p' ∈ d.labels x, (d.bandMass x)⁻¹ ^ 2 * ‖((dyadicBump ((∏ i, p i : ℕ) / Y) * dyadicBump ((∏ i, p' i : ℕ) / Y) : ℝ) : ℂ) * pairError A₀ x d Y (∏ i, p i) (∏ i, p' i) - (if Unshared p p' then ((dyadicBump ((∏ i, p i : ℕ) / Y) * dyadicBump ((∏ i, p' i : ℕ) / Y) : ℝ) : ℂ) * ∑ z ∈ padSet x d (padCount x), if GoodPads p p' z then (padWeight x d z : ℂ) * liftError A₀ x d Y p p' else 0 else 0)‖ ≤ 16 * Y ^ 2 * B * (labelWeight x d p * labelWeight x d p') * (bad p p' + if Unshared p p' then 0 else 1) by
            intro p hp p' hp'
            set η := dyadicBump ((∏ i, p i : ℕ) / Y) * dyadicBump ((∏ i, p' i : ℕ) / Y)
            have hη0 : 0 ≤ η := mul_nonneg (dyadicBump_nonneg _) (dyadicBump_nonneg _)
            have hR0 : 0 ≤ 16 * Y ^ 2 * B * (labelWeight x d p * labelWeight x d p') *
                (bad p p' + if Unshared p p' then 0 else 1) := by
              have := hbad0 p p'
              have : (0 : ℝ) ≤ if Unshared p p' then 0 else 1 := by positivity
              have := hw0 p
              have := hw0 p'
              positivity
            by_cases hη : η = 0
            · simp only [hη, Complex.ofReal_zero, zero_mul, ite_self, sub_zero, norm_zero, mul_zero]
              exact hR0
            have hab : ∀ {b : ℕ}, dyadicBump (b / Y) ≠ 0 → Y < b ∧ (b : ℝ) < 4 * Y := by
              intro b hb
              obtain ⟨h₁, h₂⟩ := lt_of_dyadicBump_ne_zero hb
              rw [one_lt_div hY0] at h₁
              rw [div_lt_iff₀ hY0] at h₂
              grind
            have hpY := hab (left_ne_zero_of_mul hη)
            have hp'Y := hab (right_ne_zero_of_mul hη)
            have hE := hB p hp p' hp' hpY.1 hp'Y.1 hpY.2 hp'Y.2
            have hVη := show (d.bandMass x)⁻¹ ^ 2 * (dyadicBump ((∏ i, p i : ℕ) / Y) * dyadicBump ((∏ i, p' i : ℕ) / Y)) ≤ 16 * Y ^ 2 * (labelWeight x d p * labelWeight x d p') by
                rw [labelWeight_eq, labelWeight_eq]
                have h₁ := dyadicBump_le_div hY0 (∏ i, p i)
                have h₂ := dyadicBump_le_div hY0 (∏ i, p' i)
                calc _
                    ≤ (d.bandMass x)⁻¹ ^ 2 * (4 * Y / (∏ i, p i) * (4 * Y / ∏ i, p' i)) := by
                      gcongr
                      exact dyadicBump_nonneg _
                  _ = _ := by ring
            by_cases hU : Unshared p p'
            · -- coprime labels: the difference is the bad-pad part
              rw [show (if Unshared p p' then (0 : ℝ) else 1) = 0 from ite_eq_left hU, add_zero]
              rw [ite_eq_left hU, show liftError A₀ x d Y p p' = pairError A₀ x d Y (∏ i, p i) (∏ i, p' i) by
                  have hmn : ∀ m n : ℕ, d.α m ≠ 0 → d.β n ≠ 0 → 2 ≤ m * n := by
                    intro m n hm hn
                    have h₁ : (2 : ℝ) ≤ m := hHm.trans (hd.α_supp m hm).1
                    have h₂ : (1 : ℝ) ≤ n := hHn.trans (hd.β_supp n hn).1
                    have : (2 : ℝ) ≤ m * n := by nlinarith
                    exact_mod_cast this
                  unfold liftError pairError
                  refine sum_congr rfl fun m _ => sum_congr rfl fun n _ => sum_congr rfl fun r _ =>
                    sum_congr rfl fun s _ => ?_
                  by_cases hc : d.α m * star (d.α r) * d.β n * star (d.β s) = 0
                  · grind
                  rw [ite_exists_eq (Nat.Coprime.prod_left fun i _ => Nat.Coprime.prod_right fun i' _ =>
                      (Nat.coprime_primes (mem_filter.1 (mem_band_of_mem_labels hp i)).2
                        (mem_filter.1 (mem_band_of_mem_labels hp' i')).2).2 (hU i i')) (prod_pos fun i _ => (mem_filter.1 (mem_band_of_mem_labels hp i)).2.pos) hY0 hpY.2 hp'Y.2 (hmn m n (by grind) (by grind)) (hmn r s (by grind) (by grind)), majorWeight]
                  unfold liftDet
                  push_cast
                  ring]
              have hsum : ∑ z ∈ padSet x d (padCount x), (if GoodPads p p' z then
                  (padWeight x d z : ℂ) * pairError A₀ x d Y (∏ i, p i) (∏ i, p' i) else 0) =
                  ((1 - bad p p' : ℝ) : ℂ) * pairError A₀ x d Y (∏ i, p i) (∏ i, p' i) := by
                rw [← hgood, Complex.ofReal_sum, sum_mul]
                exact sum_congr rfl fun z _ => by split_ifs <;> simp
              rw [hsum, ← mul_assoc, ← Complex.ofReal_mul, ← sub_mul, ← Complex.ofReal_sub,
                show η - η * (1 - bad p p') = η * bad p p' by ring, norm_mul, Complex.norm_real,
                Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hη0 (hbad0 p p'))]
              calc (d.bandMass x)⁻¹ ^ 2 * (η * bad p p' *
                    ‖pairError A₀ x d Y (∏ i, p i) (∏ i, p' i)‖)
                  = (d.bandMass x)⁻¹ ^ 2 * η * bad p p' *
                      ‖pairError A₀ x d Y (∏ i, p i) (∏ i, p' i)‖ := by ring
                _ ≤ 16 * Y ^ 2 * (labelWeight x d p * labelWeight x d p') * bad p p' * B := by
                    exact mul_le_mul (mul_le_mul_of_nonneg_right hVη (hbad0 p p')) hE (norm_nonneg _)
                      (mul_nonneg (mul_nonneg (by positivity) (mul_nonneg (hw0 p) (hw0 p')))
                        (hbad0 p p'))
                _ = _ := by ring
            · -- shared labels: the whole term
              rw [show (if Unshared p p' then (0 : ℝ) else 1) = 1 from ite_eq_right hU, ite_eq_right hU, sub_zero, norm_mul, Complex.norm_real, Real.norm_eq_abs,
                abs_of_nonneg hη0]
              calc _
                  = (d.bandMass x)⁻¹ ^ 2 * η * ‖pairError A₀ x d Y (∏ i, p i) (∏ i, p' i)‖ := by
                    ring
                _ ≤ 16 * Y ^ 2 * (labelWeight x d p * labelWeight x d p') * B := by
                    gcongr
                    exact mul_nonneg (by positivity) (mul_nonneg (hw0 p) (hw0 p'))
                _ ≤ 16 * Y ^ 2 * B * (labelWeight x d p * labelWeight x d p') * (bad p p' + 1) := by
                    have := hbad0 p p'
                    have := hw0 p
                    have := hw0 p'
                    nlinarith [mul_nonneg (mul_nonneg (mul_nonneg (by positivity)
                      hB0) (mul_nonneg (hw0 p) (hw0 p'))) (hbad0 p p')]) p hp p' hp'
    _ = 16 * Y ^ 2 * B * (∑ p ∈ d.labels x, ∑ p' ∈ d.labels x,
          labelWeight x d p * labelWeight x d p' * bad p p' +
        ∑ p ∈ d.labels x, ∑ p' ∈ d.labels x,
          if Unshared p p' then 0 else labelWeight x d p * labelWeight x d p') := by
        rw [← sum_add_distrib, mul_sum]
        refine sum_congr rfl fun p _ => ?_
        rw [← sum_add_distrib, mul_sum]
        grind
    _ ≤ 16 * Y ^ 2 * B * (∑ p ∈ d.labels x, ∑ p' ∈ d.labels x,
          labelWeight x d p * labelWeight x d p' * (c * ε) + K ^ 2 * ε) := by
        gcongr with p _ p' _
        · exact mul_nonneg (hw0 p) (hw0 p')
        · set μ := padWeight x d (J := (Erdos408.OneSided.padCount x))
          have hw0 : ∀ z, 0 ≤ μ z := fun z =>
            prod_nonneg fun c _ => one_div_mul_harmonicMass_nonneg (hV c.1) _
          have hite : ∀ (P : Prop) [Decidable P] (z : Fin K × Fin (Erdos408.OneSided.padCount x) → ℕ), 0 ≤ if P then μ z else 0 :=
            by grind
          have hind : ∀ z, (if GoodPads p p' z then 0 else μ z) ≤
              ∑ c, ∑ c', (if c ≠ c' then if z c = z c' then μ z else 0 else 0) +
                ∑ c, (if z c = p c.1 then μ z else 0) + ∑ c, if z c = p' c.1 then μ z else 0 := by
            intro z
            have h₁ : 0 ≤ ∑ c, ∑ c', if c ≠ c' then if z c = z c' then μ z else 0 else 0 :=
              sum_nonneg fun c _ => sum_nonneg fun c' _ => by grind
            have h₂ : 0 ≤ ∑ c, if z c = p c.1 then μ z else 0 := sum_nonneg fun c _ => hite _ z
            have h₃ : 0 ≤ ∑ c, if z c = p' c.1 then μ z else 0 := sum_nonneg fun c _ => hite _ z
            split_ifs with hG
            · linarith
            · unfold GoodPads at hG
              rw [not_and_or] at hG
              rcases hG with hinj | hlab
              · obtain ⟨c, c', hzz, hcc⟩ : ∃ c c', z c = z c' ∧ c ≠ c' := by
                  by_contra hno
                  push Not at hno
                  exact hinj fun c c' h => hno c c' h
                have : μ z ≤ ∑ c, ∑ c', if c ≠ c' then if z c = z c' then μ z else 0 else 0 := by
                  refine le_trans ?_ (single_le_sum (fun c _ => sum_nonneg fun c' _ => by
                    grind) (mem_univ c))
                  refine le_trans ?_ (single_le_sum (f := fun c' => if c ≠ c' then
                    if z c = z c' then μ z else 0 else 0) (fun c' _ => by
                      grind) (mem_univ c'))
                  grind
                linarith
              · push Not at hlab
                obtain ⟨c, hc⟩ := hlab
                by_cases hcp : z c = p c.1
                · have : μ z ≤ ∑ c, if z c = p c.1 then μ z else 0 := by
                    refine le_trans ?_ (single_le_sum (f := fun c => if z c = p c.1 then μ z else 0)
                      (fun c _ => hite _ z) (mem_univ c))
                    grind
                  linarith
                · have : μ z ≤ ∑ c, if z c = p' c.1 then μ z else 0 := by
                    refine le_trans ?_ (single_le_sum (f := fun c => if z c = p' c.1 then μ z else 0)
                      (fun c _ => hite _ z) (mem_univ c))
                    grind
                  linarith
          have hw0' : ∀ (c : Fin K × Fin (Erdos408.OneSided.padCount x)), ∀ y ∈ band x (d.a c.1),
              0 ≤ 1 / ((y : ℝ) * harmonicMass (band x (d.a c.1))) :=
            fun c y _ => one_div_mul_harmonicMass_nonneg (hV c.1) y
          have hw1 : ∀ c : Fin K × Fin (Erdos408.OneSided.padCount x), ∑ y ∈ band x (d.a c.1),
              1 / ((y : ℝ) * harmonicMass (band x (d.a c.1))) = 1 :=
            fun c => sum_one_div_mul_harmonicMass (hV c.1)
          have hεc : ∀ (c : Fin K × Fin (Erdos408.OneSided.padCount x)), ∀ y ∈ band x (d.a c.1),
              1 / (y * harmonicMass (band x (d.a c.1))) ≤ ε := by grind
          calc _
              ≤ _ :=
                sum_le_sum fun z _ => hind z
            _ = ∑ c, ∑ c', (if c ≠ c' then ∑ z ∈ padSet x d (Erdos408.OneSided.padCount x), if z c = z c' then μ z else 0
                    else 0) +
                  ∑ c, ∑ z ∈ padSet x d (Erdos408.OneSided.padCount x), (if z c = p c.1 then μ z else 0) +
                  ∑ c, ∑ z ∈ padSet x d (Erdos408.OneSided.padCount x), if z c = p' c.1 then μ z else 0 := by
                rw [sum_add_distrib, sum_add_distrib, sum_comm, sum_comm (s := padSet x d (Erdos408.OneSided.padCount x)),
                  sum_comm (s := padSet x d (Erdos408.OneSided.padCount x))]
                congr 2
                refine sum_congr rfl fun c _ => ?_
                rw [sum_comm]
                refine sum_congr rfl fun c' _ => ?_
                simp
            _ ≤ ∑ _c : Fin K × Fin (Erdos408.OneSided.padCount x), ∑ _c' : Fin K × Fin (Erdos408.OneSided.padCount x), ε + ∑ _c : Fin K × Fin (Erdos408.OneSided.padCount x), ε +
                  ∑ _c : Fin K × Fin (Erdos408.OneSided.padCount x), ε := by
                gcongr with c _ c' _ c _ c _
                · split_ifs with hcc
                  · exact sum_piFinset_ite_eq_eq_le hw0' hw1 hεc hcc
                  · exact hε0
                · exact sum_piFinset_ite_eq_le hw0' hw1 hε0 hεc c (p c.1)
                · exact sum_piFinset_ite_eq_le hw0' hw1 hε0 hεc c (p' c.1)
            _ = ((K * Erdos408.OneSided.padCount x : ℕ) ^ 2 + 2 * (K * Erdos408.OneSided.padCount x : ℕ)) * ε := by
                simp only [sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
                push_cast
                ring
        · have hw0 : ∀ p, 0 ≤ labelWeight x d p := fun p =>
            prod_nonneg fun i _ => one_div_mul_harmonicMass_nonneg (hV i) _
          calc _
              ≤ _ :=
                sum_le_sum fun p _ => sum_le_sum fun p' _ => (show ∀ p p' : Fin K → ℕ, (if Unshared p p' then 0 else labelWeight x d p * labelWeight x d p') ≤ ∑ i, ∑ i', labelWeight x d p * if p' i' = p i then labelWeight x d p' else 0 by
                    intro p p'
                    split_ifs with hU
                    · exact sum_nonneg fun i _ => sum_nonneg fun i' _ =>
                        mul_nonneg (hw0 p) (by grind)
                    · unfold Unshared at hU
                      push Not at hU
                      obtain ⟨i, i', hii⟩ := hU
                      refine le_trans ?_ (single_le_sum (fun i _ => sum_nonneg fun i' _ =>
                        mul_nonneg (hw0 p) (by grind)) (mem_univ i))
                      refine le_trans ?_ (single_le_sum (f := fun i' => labelWeight x d p *
                        if p' i' = p i then labelWeight x d p' else 0) (fun i' _ =>
                          mul_nonneg (hw0 p) (by grind)) (mem_univ i'))
                      grind) p p'
            _ = ∑ p ∈ d.labels x, labelWeight x d p * ∑ i, ∑ i',
                  ∑ p' ∈ d.labels x, if p' i' = p i then labelWeight x d p' else 0 := by
                refine sum_congr rfl fun p _ => ?_
                simp only [mul_sum]
                exact (sum_sum_sum_comm _ _ _ _).symm
            _ ≤ ∑ p ∈ d.labels x, labelWeight x d p * ∑ _i : Fin K, ∑ _i' : Fin K, ε := by
                refine sum_le_sum fun p _ => mul_le_mul_of_nonneg_left (sum_le_sum fun i _ =>
                  sum_le_sum fun i' _ => ?_) (hw0 p)
                exact sum_piFinset_ite_eq_le (fun i y _ => one_div_mul_harmonicMass_nonneg (hV i) y)
                  (fun i => sum_one_div_mul_harmonicMass (hV i)) hε0 hε i' (p i)
            _ = K ^ 2 * ε := by
                rw [← sum_mul, sum_labelWeight hV, one_mul]
                simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
                ring
    _ = _ := by
        simp_rw [← sum_mul, ← mul_sum, sum_labelWeight hV, mul_one]
        rw [sum_labelWeight hV]
        ring
