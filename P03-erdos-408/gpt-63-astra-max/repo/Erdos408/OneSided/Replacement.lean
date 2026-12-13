module

public import Erdos408.OneSided.Decomposition.Bound
public import Erdos408.OneSided.Moment.Memory

/-!
# The lift identity and the collisions

PD §4.9 and Lemma 4.1 (`blueprint/one_sided_type_ii.md` §4, §5.6, Lemmas 1.1–1.2). Up to
errors smaller than any power of `L` times `XY`, the difference `Q_Y - Q_Y^maj` of the
Cauchy square and the major sum is `∑_{d₀ = 2^k, k ≤ L} d₀⁻¹ ⟨f, 𝒯 f⟩`.

* Shared labels. The pairs of label products sharing a prime contribute
  `O(XY L^{4C + 3 + 3A₀} e^{-L^{a₋}})` to both `Q_Y` (Lemma 1.2, through PD (3.9)) and
  `Q_Y^maj` (`mem:unshared-collisions`).
* For coprime label products the equation is `t = bmn - ars = b - a` (Lemma 1.3).
  Weight by independent ordered harmonic pads `∏ μ_i(p_{i,h})`, which have total mass one.
  Pads that are distinct and disjoint from `a, b` give exactly `∑_{d₀} d₀⁻¹ ⟨f, 𝒯 f⟩`
  (Lemma 4.1). The change of variables is `P = (Dbm, s)`, `Q = (Dar, n)`, using the
  measure identity `D⁻¹ ∏ V_i^{-(J+2)} = ∏ μ_i(pads) ∏ V_i^{-2}`, roughness, and automatic
  primitivity.
* Pad collisions have probability `≤ C_K M² e^{-L^{a₋}}`, against the absolute raw and
  comparison squares `O(XY L^{4C + 3 + 3A₀})`.

The pieces are in `Decomposition/`: `Count` and `Pair` bound the pair error `E(a, b)`,
`Lists` and `LiftSum` prove the lift identity, `Measure` and `Collision` bound the
collision probabilities, `Bound` assembles them at one `x`, and `Eventually` supplies the
growth facts.
-/

@[expose] public section

namespace Erdos408.OneSided

section
open Filter Finset
variable {K : ℕ}

/-- Lemma 4.1 with the shared-label and pad-collision bounds: `Q_Y - Q_Y^maj` is the sum
of `d₀⁻¹ ⟨f, 𝒯 f⟩` over the pad dyads, up to `O(X Y L^{-D'})` for every `D'`. -/
theorem eventually_square_decomposition {C CX alo ahi g : ℝ} (hCX : 1 ≤ CX)
    (halo : 1 / 10 < alo) (hahi : ahi < 1 / 5) (hg : 0 < g) (q A₀ D' : ℝ) :
    ∃ C₀ : ℝ, ∀ᶠ x : ℝ in atTop, ∀ d : Data K, Admissible C CX alo ahi g x d → ∀ j : ℕ,
      ‖cauchySquare x d (2 ^ j) - majorSquare A₀ x d (2 ^ j) -
          ∑ k ∈ range <| ⌊Real.log x⌋₊ + 1,
            ((2 : ℂ) ^ k)⁻¹ * rowPairing q A₀ x d (2 ^ j) (2 ^ k)‖ ≤
        C₀ * d.X * 2 ^ j * Real.log x ^ (-D') := by
  -- the constant of the final decay: `L^{4C + 3} · 1568 L^{3|A₀|} · 4(K + 1)² L² · 2`
  set E : ℝ := 4 * C + 3 * |A₀| + 5
  set c₁ : ℝ := 200704 * ((K : ℝ) + 1) ^ 2
  refine ⟨1, ?_⟩
  filter_upwards [eventually_band_disjoint hg, eventually_not_dvd_of_isRough hahi,
    eventually_harmonicMass_band halo.le, eventually_two_le_rpow,
    eventually_five_mul_exp_le_roughLevel K, eventually_rpow_mul_exp_le hCX K,
    eventually_exp_lt_two_pow K,
    eventually_mul_rpow_mul_exp_le (show 0 < alo by linarith) c₁ E D',
    Real.tendsto_log_atTop.eventually_ge_atTop (1 + Real.log (17 * CX)),
    eventually_ge_atTop CX] with x hdisj hrough hmass h2 h5W h34 hpad hdecay hL hxC d hd j
  set L := Real.log x
  set J := padCount x
  set Y : ℝ := 2 ^ j
  have hCX0 : 0 < CX := by linarith
  have hx0 : 0 < x := by linarith
  have hL1 : 1 ≤ L := by
    have := Real.log_nonneg <| show (1 : ℝ) ≤ 17 * CX by linarith
    linarith
  have hL0 : 0 < L := by linarith
  have hY : 1 ≤ Y := one_le_pow₀ <| by norm_num
  have hY0 : 0 < Y := by linarith
  -- the band facts at `x`
  have hdisj' : ∀ i i', i ≠ i' → Disjoint (band x <| d.a i) (band x <| d.a i') := by
    intro i i' hii
    rcases lt_or_gt_of_ne hii with h | h
    · exact hdisj _ _ <| hd.gap i i' h
    · exact hdisj _ _ (hd.gap i' i h) |>.symm
  have hrough' : ∀ i, ∀ r ∈ band x <| d.a i, ∀ m : ℕ, m ≠ 0 → IsRough x m → ¬ r ∣ m :=
    fun i => hrough _ (hd.window i).2
  have hV : ∀ i, 0 < harmonicMass (band x <| d.a i) := fun i => by
    linarith [(hmass _ (hd.window i).1).1]
  have hle15 : ∀ i, L ^ d.a i ≤ L ^ᵣ (1 / 5) := fun i =>
    Real.rpow_le_rpow_of_exponent_le hL1 <| hd.window i |>.2.trans hahi.le
  -- the scales
  have hHm : 2 ≤ d.Hm := h2 _ hd.γ_ge |>.trans hd.Hm_ge
  have hHn : 1 ≤ d.Hn := by linarith [(h2 _ hd.γ_ge).trans hd.Hn_ge]
  have hXge : x / CX ≤ d.X := hd.X_ge
  have hX : 1 ≤ d.X := le_trans (by rw [le_div_iff₀ hCX0]; linarith) hXge
  have hlog : 1 + Real.log (17 * d.X) ≤ 2 * L := by
    have : Real.log (17 * d.X) ≤ Real.log (17 * CX) + L := by
      rw [← Real.log_mul (by positivity) hx0.ne', mul_assoc]
      exact Real.log_le_log (by positivity) <| by unfold Data.X; linarith [hd.X_le]
    linarith
  -- label products are at most `e^{2K L^{1/5}}`, so `5Y ≤ W` and `Y ≤ X^{1/4}` when relevant
  have hlab : ∀ p ∈ d.labels x,
      ((∏ i, p i : ℕ) : ℝ) ≤ Real.exp (2 * K * L ^ᵣ (1 / 5)) := by
    intro p hp
    rw [Nat.cast_prod]
    refine labelProduct_bounds (mem_band_of_mem_labels hp) |>.2.trans <| Real.exp_le_exp.2 ?_
    have : ∑ i, L ^ d.a i ≤ ∑ _i : Fin K, L ^ᵣ (1 / 5) := sum_le_sum fun i _ => hle15 i
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at this
    linarith
  have hYW : ∀ p ∈ d.labels x, Y < (∏ i, p i : ℕ) → 5 * Y ≤ roughLevel x := fun p hp hpY =>
    by linarith [hlab p hp]
  -- pad products are below `2^{⌊L⌋ + 1}`
  have hN : ∀ z ∈ padSet x d J, ∏ c, z c < 2 ^ (⌊L⌋₊ + 1) := by
    intro z hz
    have hzle : ((∏ c, z c : ℕ) : ℝ) ≤ Real.exp (2 * K * J * L ^ᵣ (1 / 5)) := by
      calc ((∏ c, z c : ℕ) : ℝ) = ∏ c, (z c : ℝ) := Nat.cast_prod _ _
        _ ≤ ∏ _c : Fin K × Fin J, Real.exp (2 * L ^ᵣ (1 / 5)) :=
            prod_le_prod₀ (fun c _ => Nat.cast_nonneg _) fun c _ =>
              le_exp_of_mem_band (mem_band_of_mem_padSet hz c) |>.trans
                <| Real.exp_le_exp.2 <| by linarith [hle15 c.1]
        _ = Real.exp (2 * K * J * L ^ᵣ (1 / 5)) := by
            rw [prod_const, card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
              ← Real.exp_nat_mul]
            push_cast
            ring_nf
    exact_mod_cast hzle.trans_lt hpad
  -- every atom `μ_i(p)` is at most `ε = 2 e^{-L^{a₋}}`
  set ε := 2 * Real.exp (-L ^ alo)
  have hε0 : 0 ≤ ε := by positivity
  have hε : ∀ i, ∀ y ∈ band x <| d.a i, 1 / ((y : ℝ) * harmonicMass (band x <| d.a i)) ≤ ε := by
    intro i y hy
    have hy₁ : Real.exp (L ^ alo) ≤ y := Real.exp_le_exp.2
      (Real.rpow_le_rpow_of_exponent_le hL1 (hd.window i).1) |>.trans <| exp_le_of_mem_band hy
    have hVi := hmass _ (hd.window i).1 |>.1
    have hyV : Real.exp (L ^ alo) / 2 ≤ y * harmonicMass (band x <| d.a i) := by
      have := Real.exp_pos <| L ^ alo
      nlinarith
    rw [div_le_iff₀ <| by linarith [Real.exp_pos (L ^ alo)]]
    calc (1 : ℝ) = ε * (Real.exp (L ^ alo) / 2) := by
          simp only [ε, Real.exp_neg]
          field_simp
      _ ≤ ε * (y * harmonicMass (band x <| d.a i)) := by gcongr
  -- the pair error
  have hα : ∀ m, ‖d.α m‖ ≤ L ^ C := fun m => by
    by_cases h : d.α m = 0
    · rw [h, norm_zero]; positivity
    · exact hd.α_supp m h |>.2.2.2
  have hβ : ∀ n, ‖d.β n‖ ≤ L ^ C := fun n => by
    by_cases h : d.β n = 0
    · rw [h, norm_zero]; positivity
    · exact hd.β_supp n h |>.2.2.2
  set B := d.X / Y * L ^ (4 * C) * L ^ 3 * (160 + 1408 * L ^ (3 * A₀))
  have hB0 : 0 ≤ B := by positivity
  have hB : ∀ p ∈ d.labels x, ∀ p' ∈ d.labels x, Y < (∏ i, p i : ℕ) →
      Y < (∏ i, p' i : ℕ) → ((∏ i, p i : ℕ) : ℝ) < 4 * Y → ((∏ i, p' i : ℕ) : ℝ) < 4 * Y →
      ‖pairError A₀ x d Y (∏ i, p i) <| ∏ i, p' i‖ ≤ B := by
    intro p hp p' _ hpY hp'Y hpY4 hp'Y4
    -- `(17X)^{3/4} Y ≤ (17X)^{3/4} e^{2K L^{1/5}} ≤ X`
    have h34' : (17 * d.X) ^ᵣ (3 / 4) ≤ d.X / Y := by
      rw [le_div_iff₀ hY0]
      have := h34 d.X hXge
      have := Real.rpow_nonneg (show (0 : ℝ) ≤ 17 * d.X by linarith) (3 / 4 : ℝ)
      nlinarith [hlab p hp]
    exact norm_pairError_le_of A₀ hL1 hα hβ (by linarith) hHn hX hlog hY0 h34' hpY hp'Y hpY4
      hp'Y4
  refine norm_square_decomposition_le q A₀ hd hdisj' hrough' hHm hHn hV hY hYW hN hε0 hε hB0
    hB |>.trans ?_
  -- the decay: `16 Y² B (K² + (KJ)² + 2KJ) ε ≤ X Y c₁ L^E e^{-L^{a₋}} ≤ X Y L^{-D'}`
  have hJ : (J : ℝ) ≤ L := by
    refine Nat.floor_le (by positivity) |>.trans ?_
    calc L ^ᵣ (1 / 100) ≤ L ^ᵣ 1 := Real.rpow_le_rpow_of_exponent_le hL1 <| by norm_num
      _ = L := Real.rpow_one L
  have hA : 160 + 1408 * L ^ (3 * A₀) ≤ 1568 * L ^ (3 * |A₀|) := by
    have h₁ : L ^ (3 * A₀) ≤ L ^ (3 * |A₀|) :=
      Real.rpow_le_rpow_of_exponent_le hL1 <| by linarith [le_abs_self A₀]
    have h₂ : 1 ≤ L ^ (3 * |A₀|) := Real.one_le_rpow hL1 <| by positivity
    linarith
  have hKJ : (K : ℝ) ^ 2 + (((K * J : ℕ) : ℝ) ^ 2 + 2 * (K * J : ℕ)) ≤
      4 * ((K : ℝ) + 1) ^ 2 * L ^ 2 := by
    push_cast
    have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg _
    have hJ0 : (0 : ℝ) ≤ J := Nat.cast_nonneg _
    have hKL : (K : ℝ) * J ≤ (K + 1) * L := mul_le_mul (by linarith) hJ hJ0 <| by linarith
    have hKL' : (K : ℝ) ≤ (K + 1) * L := by nlinarith
    have hKJ0 : (0 : ℝ) ≤ K * J := mul_nonneg hK0 hJ0
    nlinarith [mul_le_mul hKL hKL hKJ0 (by positivity), mul_le_mul hKL' hKL' hK0 (by positivity),
      mul_le_mul hKL' (le_refl <| (K + 1 : ℝ) * L) (by positivity) (by positivity)]
  have hLE : L ^ E = L ^ (4 * C) * L ^ 3 * L ^ (3 * |A₀|) * L ^ 2 := by
    rw [show E = 4 * C + 3 + 3 * |A₀| + 2 by ring, Real.rpow_add hL0, Real.rpow_add hL0,
      Real.rpow_add hL0, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num,
      show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, Real.rpow_natCast]
  have hbr : 16 * (L ^ (4 * C) * L ^ 3 * (160 + 1408 * L ^ (3 * A₀))) *
      ((K : ℝ) ^ 2 + (((K * J : ℕ) : ℝ) ^ 2 + 2 * (K * J : ℕ))) * ε ≤ L ^ (-D') := by
    refine le_trans ?_ hdecay
    rw [hLE]
    have hL4 : 0 ≤ L ^ (4 * C) * L ^ 3 := by positivity
    have hexp : 0 ≤ Real.exp (-L ^ alo) := Real.exp_pos _ |>.le
    calc 16 * (L ^ (4 * C) * L ^ 3 * (160 + 1408 * L ^ (3 * A₀))) *
          ((K : ℝ) ^ 2 + (((K * J : ℕ) : ℝ) ^ 2 + 2 * (K * J : ℕ))) * ε
        ≤ 16 * (L ^ (4 * C) * L ^ 3 * (1568 * L ^ (3 * |A₀|))) *
          (4 * ((K : ℝ) + 1) ^ 2 * L ^ 2) * ε := by
          gcongr
      _ = c₁ * (L ^ (4 * C) * L ^ 3 * L ^ (3 * |A₀|) * L ^ 2) * Real.exp (-L ^ alo) := by
          simp only [c₁, ε]
          ring
  calc 16 * Y ^ 2 * B * ((K : ℝ) ^ 2 + (((K * J : ℕ) : ℝ) ^ 2 + 2 * (K * J : ℕ))) * ε
      = d.X * Y * (16 * (L ^ (4 * C) * L ^ 3 * (160 + 1408 * L ^ (3 * A₀))) *
          ((K : ℝ) ^ 2 + (((K * J : ℕ) : ℝ) ^ 2 + 2 * (K * J : ℕ))) * ε) := by
        simp only [B]
        field_simp
    _ ≤ d.X * Y * L ^ (-D') := by
        gcongr
    _ = 1 * d.X * 2 ^ j * L ^ (-D') := by ring

end

/-!
# The replacement of the determinant equation

Interface 2 of `blueprint/one_sided_type_ii.md` (§5, PD Proposition 4.1): the Cauchy
square and the major sum differ by `O(X Y L^{-D₁ - 1})`. It follows from four estimates.

* `eventually_square_decomposition` (§5.6, Lemma 4.1, in `Decomposition.lean`): up to the
  shared-label parts and the pad collisions, `Q_Y - Q_Y^maj` is `∑_{d₀} d₀⁻¹ ⟨f, 𝒯 f⟩` over the
  pad dyads `d₀ = 2^k`, `k ≤ L`.
* `eventually_goodness_removal` (§5.6): the good-state projections change `⟨f, 𝒯 f⟩` by
  less than any power of `L` times `UV`.
* `eventually_detMoment` (§§5.4–5.5): the determinant moment is at most `UV L^{-E₀ N}`.
  This is the root replacement (PD Lemma 3.4) and the signed-memory bound (PD §4).
* `eventually_pairing_of_moment` (§5.1, in `Pairing.lean`): a moment bound with precision `E` gives
  `⟨f, 𝒜 f⟩ ≪ UV L^{4C - E}`.

The damping exponent of the lift is a free parameter; the replacement uses `q = 1/2`.
-/

open Filter Finset Real
variable {K : ℕ}

/-- Removing the good-state projections changes `⟨f, 𝒯 f⟩` by `O(UV L^{-D'})` for every
`D'`, where `UV = d₀ Y X`. -/
theorem eventually_goodness_removal {q C CX alo ahi g : ℝ} (hq : 0 < q) (hq₁ : q < 1)
    (hCX : 1 ≤ CX) (halo : 1 / 10 < alo) (hahi : ahi < 1 / 5) (hg : 0 < g) (A₀ D' : ℝ) :
    ∃ C₀ : ℝ, ∀ᶠ x : ℝ in atTop, ∀ d : Data K, Admissible C CX alo ahi g x d → ∀ j k : ℕ,
      ‖rowPairing q A₀ x d (2 ^ j) (2 ^ k) - pairing q A₀ x d (2 ^ j) (2 ^ k)‖ ≤
        C₀ * (2 ^ k * 2 ^ j * d.X) * Real.log x ^ (-D') := by
  obtain ⟨C₀, hC₀⟩ := eventually_badMass_le (K := K) (C := C) hq hq₁ hCX halo hahi hg A₀
  set E := 4 * C + 3 * A₀ + D'
  -- `L^E ≤ exp(L^{α₋}/8)` eventually: `exp(z) / z^{E/α₋} → ∞` at `z = L^{α₋}/8`
  have halo₀ : 0 < alo := by linarith
  have hexp := tendsto_exp_div_rpow_atTop (E / alo) |>.comp
    <| tendsto_rpow_atTop halo₀ |>.comp Real.tendsto_log_atTop |>.atTop_div_const
      (by norm_num : (0 : ℝ) < 8)
  refine ⟨max C₀ 0, ?_⟩
  filter_upwards [hC₀, hexp.eventually_gt_atTop ((8 : ℝ) ^ (E / alo)),
    Real.tendsto_log_atTop.eventually_ge_atTop 1, eventually_gt_atTop 0]
    with x hx hxE hL hx0 d hd j k
  have hL0 : 0 < Real.log x := by linarith
  have hX := lt_of_lt_of_le (div_pos hx0 <| by linarith) hd.X_ge
  have hx1 : 1 ≤ x := by
    by_contra h
    have := Real.log_lt_log hx0 <| not_le.1 h
    rw [Real.log_one] at this
    linarith
  have hz : 0 < Real.log x ^ alo / 8 := by positivity
  -- `L^E = 8^{E/α₋} (L^{α₋}/8)^{E/α₋} < exp(L^{α₋}/8)`
  have hLE : Real.log x ^ E ≤ Real.exp (Real.log x ^ alo / 8) := by
    have h₁ : (8 : ℝ) ^ (E / alo) * (Real.log x ^ alo / 8) ^ (E / alo) = Real.log x ^ E := by
      rw [← Real.mul_rpow (by norm_num) hz.le, mul_div_cancel₀ _ (by norm_num : (8 : ℝ) ≠ 0),
        ← Real.rpow_mul hL0.le, mul_div_cancel₀ _ halo₀.ne']
    have h₂ := lt_div_iff₀ (Real.rpow_pos_of_pos hz _) |>.1 hxE
    rw [← h₁]
    exact h₂.le
  calc _ ≤ Real.log x ^ (4 * C) * (stateMass x d * badMass q A₀ x d (2 ^ j) (2 ^ k)) :=
      le_of_le_of_eq (norm_rowPairing_sub_pairing_le hd hx1 A₀ _ _) <| by ring
    _ ≤ Real.log x ^ (4 * C) * (max C₀ 0 * (2 ^ k * 2 ^ j * d.X) * Real.log x ^ (3 * A₀) *
          Real.exp (-Real.log x ^ alo / 8)) := by
        refine mul_le_mul_of_nonneg_left (hx d hd j k |>.trans ?_) <| by positivity
        gcongr
        exact le_max_left _ _
    _ = max C₀ 0 * (2 ^ k * 2 ^ j * d.X) * Real.log x ^ (-D') *
          (Real.log x ^ E * Real.exp (-(Real.log x ^ alo / 8))) := by
        rw [show E = 4 * C + 3 * A₀ + D' from rfl, Real.rpow_add hL0, Real.rpow_add hL0,
          Real.rpow_neg hL0.le, neg_div]
        field_simp
    _ ≤ _ :=
      le_of_le_of_eq (by
        refine mul_le_mul_of_nonneg_left ?_ <| by positivity
        rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one <| Real.exp_pos _]
        exact hLE) <| mul_one _

/-- The final comparison: for `L ≥ 8`, `8E + 1 ≤ L^{1/100}` and `2 ≤ n ≤ L^{1/2} + 2`,
`exp(-L^{0.76}) + 30 L^{-(E + 1) n} ≤ L^{-E n}`. -/
private theorem exp_add_thirty_mul_rpow_le {E L n : ℝ} (hE : 0 < E) (hL : 8 ≤ L)
    (hLE : 8 * E + 1 ≤ L ^ᵣ (1 / 100)) (hn₂ : 2 ≤ n) (hn : n ≤ L ^ᵣ (1 / 2) + 2) :
    Real.exp (-L ^ᵣ (76 / 100)) + 30 * L ^ (-((E + 1) * n)) ≤ L ^ (-(E * n)) := by
  have hL0 : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  obtain ⟨hs2, -⟩ := two_le_rpow_half_of_four_le <| show 4 ≤ L by linarith
  set a := L ^ (-(E * n)) with ha
  -- the first term: `L^{-(E + 1) n} = a L^{-n} ≤ a / 64`
  have hLn : L ^ (-n) ≤ 1 / 64 :=
    calc L ^ (-n) ≤ L ^ᵣ (-2) := Real.rpow_le_rpow_of_exponent_le hL1 <| by linarith
      _ = 1 / (L * L) := by
          rw [Real.rpow_neg hL0.le, show (2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast]
          ring
      _ ≤ 1 / 64 := by
          gcongr
          calc (64 : ℝ) = 8 * 8 := by norm_num
            _ ≤ L * L := mul_le_mul hL hL (by norm_num) hL0.le
  have h₁ : 30 * L ^ (-((E + 1) * n)) ≤ a / 2 := by
    have hsplit : L ^ (-((E + 1) * n)) = a * L ^ (-n) := by
      rw [ha, ← Real.rpow_add hL0]
      ring_nf
    rw [hsplit]
    have ha0 : 0 ≤ a := by positivity
    calc 30 * (a * L ^ (-n)) ≤ 30 * (a * (1 / 64)) := by gcongr
      _ ≤ a / 2 := by linarith
  -- the second term: `E n log L + log 2 ≤ 8E L^{3/4} + 1 ≤ L^{3/4} L^{1/100} = L^{0.76}`
  have hlog : Real.log L ≤ 4 * L ^ᵣ (1 / 4) := by
    have := Real.log_le_rpow_div hL0.le <| show (0 : ℝ) < 1 / 4 by norm_num
    linarith
  have hn' : n ≤ 2 * L ^ᵣ (1 / 2) := by linarith
  have hn0 : 0 ≤ n := by linarith
  have hlog0 : 0 ≤ Real.log L := Real.log_nonneg hL1
  have hprod : E * n * Real.log L ≤ 8 * E * L ^ᵣ (3 / 4) :=
    calc E * n * Real.log L ≤ E * (2 * L ^ᵣ (1 / 2)) * (4 * L ^ᵣ (1 / 4)) := by
          gcongr
      _ = 8 * E * (L ^ᵣ (1 / 2) * L ^ᵣ (1 / 4)) := by ring
      _ = 8 * E * L ^ᵣ (3 / 4) := by
          rw [← Real.rpow_add hL0]
          norm_num
  have hbig : 8 * E * L ^ᵣ (3 / 4) + 1 ≤ L ^ᵣ (76 / 100) := by
    have h34 : 1 ≤ L ^ᵣ (3 / 4) := Real.one_le_rpow hL1 <| by norm_num
    calc 8 * E * L ^ᵣ (3 / 4) + 1 ≤ L ^ᵣ (3 / 4) * (8 * E + 1) := by linarith
      _ ≤ L ^ᵣ (3 / 4) * L ^ᵣ (1 / 100) := by gcongr
      _ = L ^ᵣ (76 / 100) := by
          rw [← Real.rpow_add hL0]
          norm_num
  have h₂ : Real.exp (-L ^ᵣ (76 / 100)) ≤ a / 2 := by
    have hlog2 : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
    have : a / 2 = Real.exp (Real.log L * (-(E * n)) - Real.log 2) := by
      rw [ha, Real.rpow_def_of_pos hL0, Real.exp_sub, Real.exp_log two_pos]
    rw [this]
    exact Real.exp_le_exp.2 <| by linarith
  linarith

/-- The determinant moment (PD (4.1)): for `K ≥ K₀`, it is at most `UV L^{-E₀ N}`. -/
theorem eventually_detMoment {q C CX alo ahi Dstar g : ℝ} (hq : 0 < q) (hq₁ : q < 1)
    (hC : 0 < C) (hD : 0 < Dstar) (hCX : 1 ≤ CX) (halo : 1 / 10 < alo) (hahi : ahi < 1 / 5)
    (hK : bandThreshold Dstar C ≤ K) (hg : 0 < g) :
    ∀ᶠ x : ℝ in atTop, ∀ d : Data K, Admissible C CX alo ahi g x d → ∀ j k : ℕ,
      ‖detMoment q (arcExp Dstar C) x d (2 ^ j) <| 2 ^ k‖ ≤
        2 ^ k * 2 ^ j * d.X *
          Real.log x ^ (-(momentPrec Dstar C * (2 * momentPower x : ℕ))) := by
  have hE : 0 < momentPrec Dstar C := by
    unfold momentPrec squarePrec
    linarith
  filter_upwards [eventually_root_replacement (C := C) (CX := CX) hq hq₁ halo hahi hg
      (arcExp Dstar C),
    eventually_norm_lineAverage_le hq hq₁ hC hD hCX halo hahi hK hg,
    Real.tendsto_log_atTop.eventually_ge_atTop 8,
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 100) |>.comp
      Real.tendsto_log_atTop).eventually_ge_atTop (8 * momentPrec Dstar C + 1),
    eventually_gt_atTop 0] with x hroot hline hL hLE hx0 d hd j k
  set L := Real.log x
  have hLE' := hLE
  have hHm := Real.rpow_pos_of_pos hx0 _ |>.trans_le hd.Hm_ge
  have hHn := Real.rpow_pos_of_pos hx0 _ |>.trans_le hd.Hn_ge
  have hX := mul_pos hHm hHn
  obtain ⟨hn₂, hn⟩ := two_mul_momentPower_bounds <| show 0 < L by linarith
  set B := L ^ (-((momentPrec Dstar C + 1) * ((2 * momentPower x : ℕ) : ℝ)))
  have hB : 0 ≤ B := Real.rpow_nonneg (by linarith) _
  -- the Riemann sum is an average of `15 n³ / n³` line averages at corners in the root box
  have hRS : ‖rootRiemannSum q (arcExp Dstar C) x d (2 ^ j) <| 2 ^ k‖ ≤ 15 * B := by
    unfold rootRiemannSum
    set n := gridSteps d
    have hU : 0 ≤ (2 : ℝ) ^ k * 2 ^ j * d.Hm := by positivity
    have hterm : ∀ i₁ ∈ range <| 15 * n, ∀ i₂ ∈ range n, ∀ i₃ ∈ range n,
        ‖lineAverage x d fun ℓ => rootMoment q (arcExp Dstar C) x d (2 ^ j) (2 ^ k)
          (2 ^ k * 2 ^ j * d.Hm * (1 + i₁ / n)) (d.Hn * (1 + i₂ / n)) (i₃ / n) ℓ‖ ≤ B := by
      intro i₁ hi₁ i₂ hi₂ i₃ hi₃
      rw [mem_range] at hi₁ hi₂ hi₃
      have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
      have h₁ : (i₁ : ℝ) / n ≤ 15 := by
        rw [div_le_iff₀ hn0]
        exact_mod_cast hi₁.le
      have h₂ : (i₂ : ℝ) / n ≤ 1 := by
        rw [div_le_iff₀ hn0, one_mul]
        exact_mod_cast hi₂.le
      refine hline d hd j k _ _ _ ?_ ?_ ?_ ?_ (by positivity) <| by
        rw [div_le_iff₀ hn0, one_mul]
        exact_mod_cast hi₃.le
      · exact le_mul_of_one_le_right hU <| le_add_of_nonneg_right <| by positivity
      · calc _ ≤ (2 : ℝ) ^ k * 2 ^ j * d.Hm * 16 :=
              mul_le_mul_of_nonneg_left (by linarith) hU
          _ = _ := by ring
      · exact le_mul_of_one_le_right hHn.le <| le_add_of_nonneg_right <| by positivity
      · exact le_of_le_of_eq (mul_le_mul_of_nonneg_left (by linarith) hHn.le) <| mul_comm _ _
    rw [norm_mul, norm_inv, norm_pow, Complex.norm_natCast]
    calc _
        ≤ ((n : ℝ) ^ 3)⁻¹ * ∑ _i₁ ∈ range <| 15 * n, ∑ _i₂ ∈ range n, ∑ _i₃ ∈ range n, B := by
          gcongr
          exact norm_sum_le_of_le _ fun i₁ hi₁ => norm_sum_le_of_le _ fun i₂ hi₂ =>
            norm_sum_le_of_le _ fun i₃ hi₃ => hterm i₁ hi₁ i₂ hi₂ i₃ hi₃
      _ = ((n : ℝ) ^ 3)⁻¹ * (15 * n ^ 3) * B := by
          simp <;> ring
      _ ≤ _ := by
          by_cases hn0 : n = 0
          · simp [hn0, hB]
          · have : (n : ℝ) ≠ 0 := by exact_mod_cast hn0
            field_simp
            rfl
  -- split off the root replacement and absorb both terms
  set UV := (2 : ℝ) ^ k * 2 ^ j * d.X
  have hUV : 0 < UV := by positivity
  set RS := rootRiemannSum q (arcExp Dstar C) x d (2 ^ j) <| 2 ^ k
  set M := detMoment q (arcExp Dstar C) x d (2 ^ j) <| 2 ^ k
  have hR := hroot d hd j k
  have hfin := exp_add_thirty_mul_rpow_le hE hL hLE' hn₂ hn
  calc _ = UV * ‖(UV : ℂ)⁻¹ * M‖ := by
        rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hUV.le,
          mul_inv_cancel_left₀ hUV.ne']
    _ ≤ UV * (‖(UV : ℂ)⁻¹ * M - (primitiveDensity : ℂ) * RS‖ +
          ‖(primitiveDensity : ℂ) * RS‖) := by
        gcongr
        have := norm_sub_norm_le ((UV : ℂ)⁻¹ * M) <| (primitiveDensity : ℂ) * RS
        linarith
    _ ≤ UV * (Real.exp (-L ^ᵣ (76 / 100)) + 2 * (15 * B)) := by
        gcongr
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul RootResidue.abs_primitiveDensity_le hRS (norm_nonneg _) <| by norm_num
    _ = UV * (Real.exp (-L ^ᵣ (76 / 100)) + 30 * B) := by ring
  gcongr

/-- Interface 2: for `K ≥ K₀`, the Cauchy square and the major sum differ by
`O(X Y L^{-D₁ - 1})` for every dyadic `Y`. -/
theorem eventually_replacement {C CX alo ahi Dstar g : ℝ} (hC : 0 < C) (hD : 0 < Dstar)
    (hCX : 1 ≤ CX) (halo : 1 / 10 < alo) (hahi : ahi < 1 / 5) (hK : bandThreshold Dstar C ≤ K)
    (hg : 0 < g) :
    ∃ C₂ : ℝ, ∀ᶠ x : ℝ in atTop, ∀ d : Data K, Admissible C CX alo ahi g x d → ∀ j : ℕ,
      ‖cauchySquare x d (2 ^ j) - majorSquare (arcExp Dstar C) x d (2 ^ j)‖ ≤
        C₂ * d.X * 2 ^ j * Real.log x ^ (-(squarePrec Dstar + 1)) := by
  have hq : (0 : ℝ) < 1 / 2 := by norm_num
  have hq₁ : (1 / 2 : ℝ) < 1 := by norm_num
  set A₀ := arcExp Dstar C
  set D₁ := squarePrec Dstar
  obtain ⟨CA, hA⟩ :=
    eventually_square_decomposition (K := K) hCX halo hahi hg (1 / 2) A₀ <| D₁ + 2
  obtain ⟨CB, hB⟩ :=
    eventually_goodness_removal (K := K) (C := C) hq hq₁ hCX halo hahi hg A₀ <| D₁ + 2
  have hM := eventually_detMoment hq hq₁ hC hD hCX halo hahi hK hg
  obtain ⟨CD, hD⟩ :=
    eventually_pairing_of_moment (K := K) (C := C) (CX := CX) (alo := alo) hq hq₁ hahi hg A₀
      <| momentPrec Dstar C
  refine ⟨|CA| + 2 * (|CB| + |CD|), ?_⟩
  filter_upwards [hA, hB, hM, hD, eventually_ge_atTop (Real.exp 1)] with x hA hB hM hD hx
  intro d hd j
  have hx0 := Real.exp_pos 1 |>.trans_le hx
  have hL : 1 ≤ Real.log x := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hx
  have hL0 : 0 < Real.log x := by linarith
  have hX := lt_of_lt_of_le (div_pos hx0 <| by linarith) hd.X_ge
  set L := Real.log x
  -- `4C - E₀ = -(D₁ + 2)`
  have hexp : 4 * C - momentPrec Dstar C = -(D₁ + 2) := by
    simp only [momentPrec, D₁]; ring
  have hP : 0 ≤ L ^ (-(D₁ + 2)) := rpow_pos_of_pos hL0 _ |>.le
  -- each pad dyad contributes `O(X Y L^{-D₁ - 2})`
  have hterm : ∀ k : ℕ, ‖((2 : ℂ) ^ k)⁻¹ * rowPairing (1 / 2) A₀ x d (2 ^ j) (2 ^ k)‖ ≤
      (|CB| + |CD|) * (d.X * 2 ^ j) * L ^ (-(D₁ + 2)) := by
    intro k
    have h₁ := hB d hd j k
    have h₂ := hD d hd j k <| hM d hd j k
    rw [hexp] at h₂
    have hUV : 0 ≤ (2 : ℝ) ^ k * 2 ^ j * d.X := by positivity
    have hrow : ‖rowPairing (1 / 2) A₀ x d (2 ^ j) <| 2 ^ k‖ ≤
        (|CB| + |CD|) * ((2 : ℝ) ^ k * 2 ^ j * d.X) * L ^ (-(D₁ + 2)) := by
      calc ‖rowPairing (1 / 2) A₀ x d (2 ^ j) <| 2 ^ k‖
          = ‖rowPairing (1 / 2) A₀ x d (2 ^ j) (2 ^ k) - pairing (1 / 2) A₀ x d (2 ^ j) (2 ^ k) +
              pairing (1 / 2) A₀ x d (2 ^ j) (2 ^ k)‖ := by rw [sub_add_cancel]
        _ ≤ CB * ((2 : ℝ) ^ k * 2 ^ j * d.X) * L ^ (-(D₁ + 2)) +
              CD * ((2 : ℝ) ^ k * 2 ^ j * d.X) * L ^ (-(D₁ + 2)) :=
          le_trans (norm_add_le _ _) <| add_le_add h₁ h₂
        _ ≤ |CB| * ((2 : ℝ) ^ k * 2 ^ j * d.X) * L ^ (-(D₁ + 2)) +
              |CD| * ((2 : ℝ) ^ k * 2 ^ j * d.X) * L ^ (-(D₁ + 2)) := by
          gcongr <;> exact le_abs_self _
        _ = (|CB| + |CD|) * ((2 : ℝ) ^ k * 2 ^ j * d.X) * L ^ (-(D₁ + 2)) := by ring
    rw [norm_mul, norm_inv, norm_pow, Complex.norm_two]
    calc _
        ≤ ((2 : ℝ) ^ k)⁻¹ * ((|CB| + |CD|) * ((2 : ℝ) ^ k * 2 ^ j * d.X) * L ^ (-(D₁ + 2))) := by
          gcongr
      _ = _ := by
          field_simp
  -- the sum over the `⌊L⌋ + 1 ≤ 2L` pad dyads
  have hS : ‖∑ k ∈ range <| ⌊L⌋₊ + 1, ((2 : ℂ) ^ k)⁻¹ * rowPairing (1 / 2) A₀ x d (2 ^ j) (2 ^ k)‖ ≤
      2 * L * ((|CB| + |CD|) * (d.X * 2 ^ j) * L ^ (-(D₁ + 2))) := by
    have hfloor : (⌊L⌋₊ : ℝ) + 1 ≤ 2 * L := by
      have := Nat.floor_le hL0.le
      linarith
    calc _ ≤ ∑ _k ∈ range <| ⌊L⌋₊ + 1, (|CB| + |CD|) * (d.X * 2 ^ j) * L ^ (-(D₁ + 2)) :=
        le_trans (norm_sum_le _ _) <| sum_le_sum fun k _ => hterm k
      _ = ((⌊L⌋₊ : ℝ) + 1) * ((|CB| + |CD|) * (d.X * 2 ^ j) * L ^ (-(D₁ + 2))) := by
          simp
    gcongr
  -- `L · L^{-D₁ - 2} = L^{-D₁ - 1}` and `L^{-D₁ - 2} ≤ L^{-D₁ - 1}`
  have hLpow : L * L ^ (-(D₁ + 2)) = L ^ (-(D₁ + 1)) := by
    rw [show -(D₁ + 1) = 1 + -(D₁ + 2) by ring, rpow_add hL0, rpow_one]
  have hmono : L ^ (-(D₁ + 2)) ≤ L ^ (-(D₁ + 1)) :=
    rpow_le_rpow_of_exponent_le hL <| by linarith
  set S := ∑ k ∈ range <| ⌊L⌋₊ + 1, ((2 : ℂ) ^ k)⁻¹ * rowPairing (1 / 2) A₀ x d (2 ^ j) (2 ^ k)
  calc _
      = _ := by
        rw [sub_add_cancel]
    _ ≤ _ := norm_add_le _ _
    _ ≤ |CA| * d.X * 2 ^ j * L ^ (-(D₁ + 1)) +
          2 * (|CB| + |CD|) * (d.X * 2 ^ j) * (L * L ^ (-(D₁ + 2))) :=
      le_trans (add_le_add (hA d hd j) hS) <| by
        have : CA * d.X * 2 ^ j * L ^ (-(D₁ + 2)) ≤ |CA| * d.X * 2 ^ j * L ^ (-(D₁ + 1)) := by
          gcongr
          exact le_abs_self _
        linarith
    _ = _ := by
        rw [hLpow]; ring

end Erdos408.OneSided
