module

public import Erdos408.Extraction.Allocation.Groups
public import Erdos408.OneSided.Bands
public import Erdos408.TwoSided.Setup

/-!
# Small-prime removal: the exact identities

Helpers for `Erdos408/TwoSided/Endpoint/Factor.lean`, E3 of
`blueprint/two_sided_correlation.md` §6.3 (PD (6.30); WD (5.12)).

* The invariance of `slotLists` when the primes that matter divide both positions or neither
  (for `markedWeight` and `markedListWeight`, see `Setup.lean`).
* The separation of the scales (`eventually_scales`, `scales_of_admissible`): the bands lie
  below the small groups, and every group lies below the slots.
* E3 (`markedListWeight_eq_removal`): if a group `g_s` has the single slot `j` and `b` ignores
  `g_s`, then `W_S^b(w) = V_{g_s}⁻¹ ∑_{p_s ∈ P_{g_s}, p_s ∣ w} W_{S'}^b(w / p_s)`, with
  `S' g_s = ∅`, as long as no `p² ∣ w` with `p ∈ P_{g_s}`.
-/

public section

namespace Erdos408.TwoSided.FactorAux

open Filter Finset

/-! ### The scales -/

/-- Eventually `1 < L`, `0 < T`, `2 L^{a_hi} < L^{0.27}` and `L^{0.46} < c L / T²⁰`. -/
theorem eventually_scales {ahi c : ℝ} (hahi : ahi < 1 / 5) (hc : 0 < c) :
    ∀ᶠ x : ℝ in atTop, 1 < Real.log x ∧ 0 < Real.log (Real.log x) ∧
      2 * Real.log x ^ ahi < Real.log x ^ (0.27 : ℝ) ∧
      Real.log x ^ (0.46 : ℝ) < c * Real.log x / Real.log (Real.log x) ^ 20 := by
  filter_upwards [Real.tendsto_log_atTop.eventually_gt_atTop 1,
    ((tendsto_rpow_atTop (show (0 : ℝ) < 0.27 - ahi by linarith)).comp Real.tendsto_log_atTop).eventually_gt_atTop 2,
    ((isLittleO_log_rpow_rpow_atTop 20 (by norm_num : (0 : ℝ) < 0.54)).comp_tendsto
      Real.tendsto_log_atTop).bound (half_pos hc)] with x hL h₁ h₂
  simp only [Function.comp_apply] at h₁ h₂
  set L := Real.log x
  have hL0 : 0 < L := by linarith
  have hT : 0 < Real.log L := Real.log_pos hL
  refine ⟨hL, hT, ?_, ?_⟩
  · have : L ^ (0.27 : ℝ) = L ^ (0.27 - ahi) * L ^ ahi := by
      rw [← Real.rpow_add hL0]; ring_nf
    rw [this]
    gcongr
  · rw [Real.norm_of_nonneg (Real.rpow_nonneg hT.le _),
      Real.norm_of_nonneg (Real.rpow_nonneg hL0.le _), show Real.log L ^ (20 : ℝ) = Real.log L ^ 20 by simp] at h₂
    rw [lt_div_iff₀ (by positivity)]
    have hsplit : L ^ (0.46 : ℝ) * L ^ (0.54 : ℝ) = L := by
      rw [← Real.rpow_add hL0]; norm_num
    have h46 : 0 < L ^ (0.46 : ℝ) := Real.rpow_pos_of_pos hL0 _
    nlinarith

/-- For `k ∣ n` and `m` coprime to `k`, `m ∣ n / k ↔ m ∣ n`. -/
theorem dvd_div_iff_of_coprime {m k n } (hk : k ∣ n) (hmk : Nat.Coprime m k) :
    m ∣ n / k ↔ m ∣ n := by
  obtain ⟨j, rfl⟩ := hk
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · simp
  · rw [Nat.mul_div_cancel_left j hk0, hmk.dvd_mul_left]

/-- Distinct primes are coprime, in the form used with `dvd_div_iff_of_coprime`. -/
theorem coprime_of_prime_ne {p q } (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    Nat.Coprime p q :=
  (Nat.coprime_primes hp hq).2 hpq

variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : ι → Finset ℕ}

section
variable {M : ℕ} {S : ι → Finset (Fin M)}

/-- Membership in the represented lists. -/
theorem mem_slotLists {n } {p } :
    p ∈ slotLists P S n ↔ (∀ g i, p g i ∈ if i ∈ S g then P g else {1}) ∧
      ∀ g, Set.InjOn (p g) (S g) ∧ ∀ i ∈ S g, p g i ∣ n := by
  simp only [slotLists, mem_filter, Fintype.mem_piFinset]

/-- The represented lists agree at `m` and `n` when each prime of a group with a slot
divides both or neither. -/
theorem slotLists_congr {m n } (h : ∀ g, ∀ i ∈ S g, ∀ p ∈ P g, p ∣ m ↔ p ∣ n) :
    slotLists P S m = slotLists P S n := by
  unfold slotLists
  grind

end

/-- **E3 (small-prime removal).** If the group `g_s` has the single slot `j`, `b` ignores the
labels of `g_s` and no `p ∈ P_{g_s}` has `p² ∣ w`, then
`W_S^b(w) = V_{g_s}⁻¹ ∑_{p_s ∈ P_{g_s}, p_s ∣ w} W_{S'}^b(w / p_s)` with `S' g_s = ∅`. -/
theorem markedListWeight_eq_removal (hpr : ∀ g, ∀ p ∈ P g, p.Prime)
    (hdisj : ∀ g h, g ≠ h → Disjoint (P g) (P h)) (q₀) {M : ℕ}
    (S) (b : (ι → Fin M → ℕ) → ℂ) (gs : ι) (j : Fin M)
    (hS : S gs = {j}) (hb : ∀ p p', (∀ g, g ≠ gs → p g = p' g) → b p = b p') {w }
    (hsq : ∀ p ∈ P gs, ¬ p ^ 2 ∣ w) :
    markedListWeight P q₀ S b w = (harmonicMass (P gs))⁻¹ *
      ∑ ps ∈ (P gs).filter (· ∣ w),
        markedListWeight P q₀ (Function.update S gs ∅) b (w / ps) := by
  set S' := Function.update S gs ∅ with hS'
  set F := (P gs).filter (· ∣ w) with hF
  have hS'gs : S' gs = ∅ := Function.update_self _ _ _
  have hS'ne : ∀ g, g ≠ gs → S' g = S g := by grind
  have hnS : ∀ i, i ≠ j → i ∉ S gs := by grind
  -- a prime of another group does not see `p_s`
  have hother : ∀ ps ∈ F, ∀ g, g ≠ gs → ∀ p ∈ P g, p ∣ w / ps ↔ p ∣ w := by
    intro ps hps g hg p hp
    obtain ⟨hps, hdvd⟩ := mem_filter.1 hps
    refine dvd_div_iff_of_coprime hdvd (coprime_of_prime_ne (hpr g p hp) (hpr gs ps hps) ?_)
    rintro rfl
    exact Finset.disjoint_left.1 (hdisj g gs hg) hp hps
  -- `ω(w / p_s) + 1 = ω(w)`
  have hlists : ∀ ps ∈ F, slotLists P S' (w / ps) = slotLists P S' w := by
    grind [slotLists_congr]
  -- the slot counts and the normalizations
  have hcard : ∑ g, (S' g).card + 1 = ∑ g, (S g).card := by
    rw [← add_sum_erase _ _ (mem_univ gs), ← add_sum_erase _ _ (mem_univ gs), hS'gs, hS,
      sum_congr rfl fun g hg => by rw [hS'ne g (ne_of_mem_erase hg)], card_empty,
      card_singleton]
    omega
  have hexp : ∀ ps ∈ F, groupPrimeCount P (w / ps) - ∑ g, ((S' g).card : ℤ) =
      (groupPrimeCount P w : ℤ) - ∑ g, ((S g).card : ℤ) := by
    intro ps hps
    have h₁ := (show ∀ ps ∈ F, groupPrimeCount P (w / ps) + 1 = groupPrimeCount P w by
        intro ps hps
        obtain ⟨hpsP, hdvd⟩ := mem_filter.1 hps
        have hgs : (P gs).filter (· ∣ w / ps) = ((P gs).filter (· ∣ w)).erase ps := by
          ext p
          simp only [mem_filter, mem_erase]
          constructor
          · rintro ⟨hp, hpd⟩
            exact ⟨by
                rintro rfl
                exact hsq p hp (by rw [pow_two]; exact Nat.mul_dvd_of_dvd_div hdvd hpd), hp, hpd.trans (Nat.div_dvd_of_dvd hdvd)⟩
          grind [dvd_div_iff_of_coprime, coprime_of_prime_ne]
        unfold groupPrimeCount
        rw [← add_sum_erase _ _ (mem_univ gs), ← add_sum_erase _ _ (mem_univ gs),
          sum_congr rfl fun g hg => Sieve.primeCount_congr (hother ps hps g (ne_of_mem_erase hg))]
        have hcard : primeCount (P gs) (w / ps) + 1 = primeCount (P gs) w := by
          unfold primeCount
          grind
        omega) ps hps
    rw [← Nat.cast_sum, ← Nat.cast_sum]
    omega
  rw [sum_congr rfl (show ∀ ps ∈ F, markedListWeight P q₀ S' b (w / ps) = (q₀ ^ ((groupPrimeCount P w : ℤ) - ∑ g, ((S g).card : ℤ)) * ∏ g, (harmonicMass (P g))⁻¹ ^ (S' g).card : ℝ) * ∑ p ∈ slotLists P S' w, b p by
      intro ps hps
      unfold markedListWeight
      grind)]
  unfold markedListWeight
  rw [show ∑ p ∈ slotLists P S w, b p = ∑ ps ∈ F, ∑ p ∈ slotLists P S' w, b p by
      rw [← sum_product']
      refine sum_nbij' (fun p => (p gs j, Function.update p gs fun _ => 1))
        (fun x => Function.update x.2 gs (Function.update (fun _ => 1) j x.1)) ?_ ?_ ?_ ?_ ?_
      · intro p hp
        rw [mem_slotLists] at hp
        rw [mem_product]
        refine ⟨mem_filter.2 ⟨?_, (hp.2 gs).2 j (by grind)⟩, ?_⟩
        · grind
        · dsimp only
          rw [mem_slotLists]
          refine ⟨fun g i => ?_, fun g => ?_⟩
          · rcases eq_or_ne g gs with rfl | hg
            · grind
            · rw [Function.update_of_ne hg, hS'ne g hg]
              grind
          · rcases eq_or_ne g gs with rfl | hg
            · rw [hS'gs, coe_empty]
              simp
            · rw [Function.update_of_ne hg, hS'ne g hg]
              exact hp.2 g
      · rintro ⟨ps, p'⟩ hx
        rw [mem_product] at hx
        obtain ⟨hps, hp'⟩ := hx
        obtain ⟨hpsP, hdvd⟩ := mem_filter.1 hps
        rw [mem_slotLists] at hp'
        dsimp only
        rw [mem_slotLists]
        refine ⟨fun g i => ?_, fun g => ?_⟩
        · rcases eq_or_ne g gs with rfl | hg
          · rw [Function.update_self]
            grind
          · rw [Function.update_of_ne hg, ← hS'ne g hg]
            grind
        · rcases eq_or_ne g gs with rfl | hg
          · rw [Function.update_self, hS, coe_singleton]
            refine ⟨Set.injOn_singleton _ _, fun i hi => ?_⟩
            grind
          · rw [Function.update_of_ne hg, ← hS'ne g hg]
            exact hp'.2 g
      · intro p hp
        rw [mem_slotLists] at hp
        simp only [Function.update_idem]
        funext g
        rcases eq_or_ne g gs with rfl | hg
        · rw [Function.update_self]
          grind
        grind
      · rintro ⟨ps, p'⟩ hx
        rw [mem_product] at hx
        obtain ⟨-, hp'⟩ := hx
        rw [mem_slotLists] at hp'
        simp only [Function.update_self, Function.update_idem, Prod.mk.injEq, true_and]
        grind
      grind, sum_const, sum_const, show ∏ g, (harmonicMass (P g))⁻¹ ^ (S g).card = (harmonicMass (P gs))⁻¹ * ∏ g, (harmonicMass (P g))⁻¹ ^ (S' g).card by
      rw [← mul_prod_erase _ _ (mem_univ gs), ← mul_prod_erase _ _ (mem_univ gs), hS'gs, hS, show ∏ g ∈ univ.erase gs, (harmonicMass (P g))⁻¹ ^ (S' g).card = ∏ g ∈ univ.erase gs, (harmonicMass (P g))⁻¹ ^ (S g).card from prod_congr rfl fun g hg => by grind,
        card_empty, card_singleton, pow_zero, pow_one, one_mul]]
  push_cast
  ring
