module

public import Erdos408.Extraction.Allocation.Euler
public import Erdos408.TwoSided.Setup
public import Erdos408.OneSided.Analysis.Divisor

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

/-! ### The scales -/

@[expose] public section

namespace Erdos408.TwoSided.FactorAux

section
open Filter Finset

/-- Eventually `1 < L`, `0 < T`, `2 L^{a_hi} < L^{0.27}` and `L^{0.46} < c L / T²⁰`. -/
theorem eventually_scales {ahi c : ℝ} (hahi : ahi < 1 / 5) (hc : 0 < c) :
    ∀ᶠ x : ℝ in atTop, 1 < Real.log x ∧ 0 < Real.log (Real.log x) ∧
      2 * Real.log x ^ ahi < Real.log x ^ᵣ 0.27 ∧
      Real.log x ^ᵣ 0.46 < c * Real.log x / Real.log (Real.log x) ^ 20 := by
  have hgap : (0 : ℝ) < 0.27 - ahi := by linarith
  filter_upwards [Real.tendsto_log_atTop.eventually_gt_atTop 1,
    (tendsto_rpow_atTop hgap |>.comp Real.tendsto_log_atTop).eventually_gt_atTop 2,
    (isLittleO_log_rpow_rpow_atTop 20 (by norm_num : (0 : ℝ) < 0.54) |>.comp_tendsto
      Real.tendsto_log_atTop).bound (half_pos hc)] with x hL h₁ h₂
  simp only [Function.comp_apply] at h₁ h₂
  set L := Real.log x
  have hL0 : 0 < L := by linarith
  have hT := Real.log_pos hL
  refine ⟨hL, hT, ?_, ?_⟩
  · have : L ^ᵣ 0.27 = L ^ (0.27 - ahi) * L ^ ahi := by
      rw [← Real.rpow_add hL0]; ring_nf
    rw [this]
    gcongr
  · rw [Real.norm_of_nonneg <| Real.rpow_nonneg hT.le _,
      Real.norm_of_nonneg <| Real.rpow_nonneg hL0.le _, show Real.log L ^ᵣ 20 = Real.log L ^ 20 by
          rw [show (20 : ℝ) = ((20 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]] at h₂
    have hT20 : 0 < Real.log L ^ 20 := by positivity
    rw [lt_div_iff₀ hT20]
    have hsplit : L ^ᵣ 0.46 * L ^ᵣ 0.54 = L := by
      rw [← Real.rpow_add hL0]; norm_num
    calc _ ≤ c / 2 * (L ^ᵣ 0.46 * L ^ᵣ 0.54) :=
        le_of_le_of_eq (mul_le_mul_of_nonneg_left h₂ (Real.rpow_pos_of_pos hL0 _).le) <| by ring
      _ = c / 2 * L := by rw [hsplit]
    nlinarith [mul_pos hc hL0]

/-- The separation of the scales at an `x` where `eventually_scales` holds: every group prime
is a prime `≤ exp(L^{0.46})`, the small-group primes are `≥ exp(L^{0.27})`, the band primes
are `< exp(L^{0.27})` and the slots start above `exp(L^{0.46})`. -/
theorem scales_of_admissible {c₀ C₀ vlo vhi alo ahi c x : ℝ} {K₀ : ℕ} {CN : ℝ}
    (hx : 0 < x) (hL : 1 < Real.log x) (hband : 2 * Real.log x ^ ahi < Real.log x ^ᵣ 0.27)
    (hslot : Real.log x ^ᵣ 0.46 < c * Real.log x / Real.log (Real.log x) ^ 20)
    {ι : Type} [Fintype ι] [DecidableEq ι] {P : ι → Finset ℕ} {big : Finset ι}
    (hadm : GroupAdmissible c₀ C₀ vlo vhi x P big) {r : ℕ} {a : Fin r → ℝ}
    (hin : InertAdmissible K₀ CN alo ahi x a) {d : ℕ} {u v : Fin (d + 1) → ℝ}
    (hsl : AdmissibleSlots c x u v) :
    (∀ g, ∀ p ∈ P g, p.Prime ∧ (p : ℝ) ≤ Real.exp (Real.log x ^ᵣ 0.46)) ∧
      (∀ g ∉ big, ∀ p ∈ P g, Real.exp (Real.log x ^ᵣ 0.27) ≤ p) ∧
      (∀ i, ∀ p ∈ band x <| a i, (p : ℝ) < Real.exp (Real.log x ^ᵣ 0.27)) ∧
      ∀ i, Real.exp (Real.log x ^ᵣ 0.46) < x ^ u i := by
  set L := Real.log x
  have hL0 : 0 < L := by linarith
  refine ⟨fun g p hp => ?_, fun g hg p hp => ?_, fun i p hp => ?_, fun i => ?_⟩
  · by_cases hg : g ∈ big
    · obtain ⟨h₁, -, h₂⟩ := mem_primesIcc.1 <| hadm.2.2.2.2.2.2.2.1 g hg hp
      exact ⟨h₁, h₂⟩
    · obtain ⟨h₁, -, h₂⟩ := mem_primesIcc.1 <| hadm.2.2.2.2.2.2.1 g hg hp
      refine ⟨h₁, h₂.trans <| Real.exp_le_exp.2 ?_⟩
      exact Real.rpow_le_rpow_of_exponent_le hL.le <| by norm_num
  · exact mem_primesIcc.1 (hadm.2.2.2.2.2.2.1 g hg hp) |>.2.1
  · refine OneSided.mem_band_bounds hp |>.2.trans_lt <| Real.exp_lt_exp.2 ?_
    exact lt_of_le_of_lt (by
          gcongr
          exacts [hL.le, (hin.2.1 i).2])
      hband
  · rw [Real.rpow_def_of_pos hx, Real.exp_lt_exp]
    refine hslot.trans_le ?_
    have := hsl.1 i
    unfold logLog at this
    exact le_of_eq_of_le (by ring) <| mul_le_mul_of_nonneg_left this hL0.le

/-- For `k ∣ n` and `m` coprime to `k`, `m ∣ n / k ↔ m ∣ n`. -/
theorem dvd_div_iff_of_coprime {m k n : ℕ} (hk : k ∣ n) (hmk : Nat.Coprime m k) :
    m ∣ n / k ↔ m ∣ n := by
  obtain ⟨j, rfl⟩ := hk
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · simp
  · rw [Nat.mul_div_cancel_left j hk0, hmk.dvd_mul_left]

/-- Distinct primes are coprime, in the form used with `dvd_div_iff_of_coprime`. -/
theorem coprime_of_prime_ne {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    Nat.Coprime p q :=
  Nat.coprime_primes hp hq |>.2 hpq

variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : ι → Finset ℕ}

section
variable {M : ℕ} {S : ι → Finset (Fin M)}

/-- Membership in the represented lists. -/
theorem mem_slotLists {n : ℕ} {p : ι → Fin M → ℕ} :
    p ∈ slotLists P S n ↔ (∀ g i, p g i ∈ if i ∈ S g then P g else {1}) ∧
      ∀ g, Set.InjOn (p g) (S g) ∧ ∀ i ∈ S g, p g i ∣ n := by
  simp only [slotLists, mem_filter, Fintype.mem_piFinset]

/-- The represented lists agree at `m` and `n` when each prime of a group with a slot
divides both or neither. -/
theorem slotLists_congr {m n : ℕ} (h : ∀ g, ∀ i ∈ S g, ∀ p ∈ P g, p ∣ m ↔ p ∣ n) :
    slotLists P S m = slotLists P S n := by
  unfold slotLists
  refine filter_congr fun p hp => ?_
  rw [Fintype.mem_piFinset] at hp
  refine forall_congr' fun g => and_congr_right fun _ => forall₂_congr fun i hi => ?_
  grind

end

/-- **E3 (small-prime removal).** If the group `g_s` has the single slot `j`, `b` ignores the
labels of `g_s` and no `p ∈ P_{g_s}` has `p² ∣ w`, then
`W_S^b(w) = V_{g_s}⁻¹ ∑_{p_s ∈ P_{g_s}, p_s ∣ w} W_{S'}^b(w / p_s)` with `S' g_s = ∅`. -/
theorem markedListWeight_eq_removal (hpr : ∀ g, ∀ p ∈ P g, p.Prime)
    (hdisj : ∀ g h, g ≠ h → Disjoint (P g) (P h)) (q₀ : ℝ) {M : ℕ}
    (S : ι → Finset (Fin M)) (b : (ι → Fin M → ℕ) → ℂ) (gs : ι) (j : Fin M)
    (hS : S gs = {j}) (hb : ∀ p p', (∀ g, g ≠ gs → p g = p' g) → b p = b p') {w : ℕ}
    (hsq : ∀ p ∈ P gs, ¬ p ^ 2 ∣ w) :
    markedListWeight P q₀ S b w = (((harmonicMass <| P gs)⁻¹ : ℝ) : ℂ) *
      ∑ ps ∈ P gs |>.filter (· ∣ w),
        markedListWeight P q₀ (Function.update S gs ∅) b (w / ps) := by
  set S' := Function.update S gs ∅ with hS'
  set F := P gs |>.filter (· ∣ w) with hF
  have hS'gs : S' gs = ∅ := Function.update_self _ _ _
  have hS'ne : ∀ g, g ≠ gs → S' g = S g := fun g hg => Function.update_of_ne hg _ _
  have hjS : j ∈ S gs := by rw [hS]; exact mem_singleton_self j
  have hnS : ∀ i, i ≠ j → i ∉ S gs := fun i hij h => hij <| mem_singleton.1 <| hS ▸ h
  -- a prime of another group does not see `p_s`
  have hother : ∀ ps ∈ F, ∀ g, g ≠ gs → ∀ p ∈ P g, p ∣ w / ps ↔ p ∣ w := by
    intro ps hps g hg p hp
    obtain ⟨hps, hdvd⟩ := mem_filter.1 hps
    refine dvd_div_iff_of_coprime hdvd <| coprime_of_prime_ne (hpr g p hp) (hpr gs ps hps) ?_
    rintro rfl
    exact Finset.disjoint_left.1 (hdisj g gs hg) hp hps
  -- `ω(w / p_s) + 1 = ω(w)`
  have hω : ∀ ps ∈ F, groupPrimeCount P (w / ps) + 1 = groupPrimeCount P w := by
    intro ps hps
    obtain ⟨hpsP, hdvd⟩ := mem_filter.1 hps
    have hgs : (P gs).filter (· ∣ w / ps) = (P gs |>.filter (· ∣ w)).erase ps := by
      ext p
      simp only [mem_filter, mem_erase]
      constructor
      · rintro ⟨hp, hpd⟩
        have hne : p ≠ ps := by
          rintro rfl
          exact hsq p hp <| by rw [pow_two]; exact Nat.mul_dvd_of_dvd_div hdvd hpd
        exact ⟨hne, hp, hpd.trans <| Nat.div_dvd_of_dvd hdvd⟩
      · rintro ⟨hne, hp, hpd⟩
        exact ⟨hp, dvd_div_iff_of_coprime hdvd
          (coprime_of_prime_ne (hpr gs p hp) (hpr gs ps hpsP) hne) |>.2 hpd⟩
    unfold groupPrimeCount
    rw [← add_sum_erase _ _ <| mem_univ gs, ← add_sum_erase _ _ <| mem_univ gs,
      sum_congr rfl fun g hg => Sieve.primeCount_congr <| hother ps hps g <| ne_of_mem_erase hg]
    have hcard : primeCount (P gs) (w / ps) + 1 = primeCount (P gs) w := by
      unfold primeCount
      rw [hgs, card_erase_add_one <| mem_filter.2 ⟨hpsP, hdvd⟩]
    omega
  -- the represented lists of `S'` do not see `p_s`
  have hlists : ∀ ps ∈ F, slotLists P S' (w / ps) = slotLists P S' w := by
    intro ps hps
    refine slotLists_congr fun g i hi p hp => ?_
    rcases eq_or_ne g gs with rfl | hg
    · grind
    · apply hother <;> assumption
  -- the slot counts and the normalizations
  have hcard : ∑ g, (S' g).card + 1 = ∑ g, (S g).card := by
    rw [← add_sum_erase _ _ <| mem_univ gs, ← add_sum_erase _ _ <| mem_univ gs, hS'gs, hS,
      sum_congr rfl fun g hg => by rw [hS'ne g <| ne_of_mem_erase hg], card_empty,
      card_singleton]
    omega
  have hprod : ∏ g, (harmonicMass <| P g)⁻¹ ^ (S g).card =
      (harmonicMass <| P gs)⁻¹ * ∏ g, (harmonicMass <| P g)⁻¹ ^ (S' g).card := by
    have he : ∏ g ∈ univ.erase gs, (harmonicMass <| P g)⁻¹ ^ (S' g).card =
        ∏ g ∈ univ.erase gs, (harmonicMass <| P g)⁻¹ ^ (S g).card :=
      prod_congr rfl fun g hg => by rw [hS'ne g <| ne_of_mem_erase hg]
    rw [← mul_prod_erase _ _ <| mem_univ gs, ← mul_prod_erase _ _ <| mem_univ gs, hS'gs, hS, he,
      card_empty, card_singleton, pow_zero, pow_one, one_mul]
  -- the lists of `S` are a mark of `g_s` times a list of `S'`
  have hsum : ∑ p ∈ slotLists P S w, b p = ∑ ps ∈ F, ∑ p ∈ slotLists P S' w, b p := by
    rw [← sum_product']
    refine sum_nbij' (fun p => (p gs j, Function.update p gs fun _ => 1))
      (fun x => Function.update x.2 gs <| Function.update (fun _ => 1) j x.1) ?_ ?_ ?_ ?_ ?_
    · intro p hp
      rw [mem_slotLists] at hp
      rw [mem_product]
      refine ⟨mem_filter.2 ⟨?_, hp.2 gs |>.2 j hjS⟩, ?_⟩
      · grind
      · dsimp only
        rw [mem_slotLists]
        refine ⟨fun g i => ?_, fun g => ?_⟩
        · rcases eq_or_ne g gs with rfl | hg
          · grind
          · simp [*]
        · rcases eq_or_ne g gs with rfl | hg
          · simp [*]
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
          rcases eq_or_ne i j with rfl | hij
          · grind
          grind
        · rw [Function.update_of_ne hg, ← hS'ne g hg]
          exact hp'.1 g i
      · rcases eq_or_ne g gs with rfl | hg
        · simp [*]
        · rw [Function.update_of_ne hg, ← hS'ne g hg]
          exact hp'.2 g
    · intro p hp
      rw [mem_slotLists] at hp
      simp only [Function.update_idem]
      funext g
      rcases eq_or_ne g gs with rfl | hg
      · rw [Function.update_self]
        funext i
        rcases eq_or_ne i j with rfl | hij
        · rw [Function.update_self]
        grind
      · rw [Function.update_of_ne hg]
    · rintro ⟨ps, p'⟩ hx
      rw [mem_product] at hx
      obtain ⟨-, hp'⟩ := hx
      rw [mem_slotLists] at hp'
      simp only [Function.update_self, Function.update_idem, Prod.mk.injEq, true_and]
      rw [Function.update_eq_self_iff]
      funext i
      grind
    · grind
  -- assemble
  have hexp : ∀ ps ∈ F, (groupPrimeCount P <| w / ps : ℤ) - ∑ g, (S' g |>.card : ℤ) =
      (groupPrimeCount P w : ℤ) - ∑ g, (S g |>.card : ℤ) := by
    intro ps hps
    have h₁ := hω ps hps
    rw [← Nat.cast_sum, ← Nat.cast_sum]
    omega
  rw [sum_congr rfl <| by
    intro ps hps
    unfold markedListWeight
    rw [hexp ps hps, hlists ps hps]]
  unfold markedListWeight
  rw [hsum, sum_const, sum_const, hprod]
  push_cast
  ring

end

/-!
# Small-prime removal: the pointwise bounds and the mean value

Helpers for `exists_integral_removal_le` in `Erdos408/TwoSided/Endpoint/Factor.lean` (E3–E4
of `blueprint/two_sided_correlation.md` §6.3): the facts of §2 that the remainder needs, with
crude but uniform constants. U7 and U9 are in `Setup.lean`.

* `abs_slotMean_le` (U6): `|C_B| ≤ (1 + L)^{d+1}`.
* `card_primeFactors_le_four_mul_log`: `ω(n) ≤ 4L` for `n ≤ x²`.
* `integral_norm_twistedPoly_sq_le`: the mean value theorem for `twistedPoly`.
-/

/-! ### U6. The slot mean -/

open Filter Finset

/-- **U6 (crude form).** `|C_B| ≤ (1 + L)^{k+1}` when `∑ v ≤ 1` and `|B| ≤ 1`. -/
theorem abs_slotMean_le {x : ℝ} (hx : 1 < x) {k : ℕ} {u v : Fin (k + 1) → ℝ}
    (hv : ∑ i, v i ≤ 1) {B : (Fin k → ℕ) → ℝ} (hB : ∀ Q, |B Q| ≤ 1) :
    |slotMean x u v B| ≤ (1 + Real.log x) ^ (k + 1) := by
  have hprimes : ∑ p ∈ primesIoc 1 x, (1 : ℝ) / p ≤ 1 + Real.log x := by
    have hsub : primesIoc 1 x ⊆ Icc 1 ⌊x⌋₊ := by
      intro p hp
      rw [mem_primesIoc_one] at hp
      exact mem_Icc.2 ⟨hp.1.one_lt.le, Nat.le_floor hp.2⟩
    calc _ ≤ 1 + Real.log ⌊x⌋₊ :=
        le_trans (by
          simp only [one_div]
          gcongr) <| OneSided.sum_Icc_inv_le _
      _ ≤ _ := by
          linarith [Real.log_le_log (by exact_mod_cast Nat.floor_pos.2 hx.le) (Nat.floor_le <| by linarith)]
  unfold slotMean
  calc _ ≤ ∑ Q ∈ slotTuples x u v, 1 / ∏ i, (Q i : ℝ) :=
      le_trans (abs_sum_le_sum_abs _ _) <| by
        refine sum_le_sum fun Q _ => ?_
        rw [abs_div, abs_of_nonneg (by positivity : (0 : ℝ) ≤ ∏ i, (Q i : ℝ))]
        exact div_le_div_of_nonneg_right (hB _) <| prod_nonneg fun i _ => Nat.cast_nonneg _
    _ ≤ (1 + Real.log x) ^ (k + 1) :=
      le_trans (Sieve.sum_inv_slotTuples_le hx hv) <| pow_le_pow_left₀ (sum_nonneg fun _ _ => by positivity) hprimes _

/-! ### Counting -/

/-- `ω(n) ≤ 4L` for `0 < n ≤ x²`. -/
theorem card_primeFactors_le_four_mul_log {x : ℝ} (hx : 1 < x) {n : ℕ} (hn : 0 < n)
    (hnx : (n : ℝ) ≤ x ^ 2) : (n.primeFactors.card : ℝ) ≤ 4 * Real.log x := by
  have hL := Real.log_pos hx
  have hε : 0 < 1 / (2 * Real.log x) := by positivity
  have h := Sieve.card_primeFactors_gt_le hx hε hn hnx
  have hfilt : n.primeFactors.filter (fun p : ℕ => x ^ (1 / (2 * Real.log x)) < (p : ℝ)) =
      n.primeFactors := by
    refine filter_true_of_mem fun p hp => ?_
    rw [show x ^ (1 / (2 * Real.log x)) = Real.exp (1 / 2) by
      rw [Real.rpow_def_of_pos <| by linarith]
      congr 1
      field_simp]
    have h2 : (2 : ℝ) ≤ p := by exact_mod_cast Nat.prime_of_mem_primeFactors hp |>.two_le
    have he : Real.exp (1 / 2) < 2 := by
      have h₁ : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by
        rw [← Real.exp_nat_mul]; norm_num
      nlinarith [Real.exp_one_lt_d9, Real.exp_pos (1 / 2)]
    linarith
  rw [hfilt] at h
  calc _ ≤ 2 / (1 / (2 * Real.log x)) := h
    _ = _ := by field_simp; ring

/-- The multiples of `m > 0` in `[1, N]` number at most `N / m`. -/
theorem card_filter_dvd_le (N : ℕ) {m : ℕ} (hm : 0 < m) :
    ((Icc 1 N |>.filter (m ∣ ·)).card : ℝ) ≤ N / m := by
  rw [show (Icc 1 N).filter (m ∣ ·) = (range N.succ).filter (fun k => k ≠ 0 ∧ m ∣ k) by
    ext k
    simp only [mem_filter, mem_Icc, mem_range]
    omega, Nat.card_multiples', le_div_iff₀ <| by exact_mod_cast hm]
  exact_mod_cast Nat.div_mul_le_self N m

/-! ### The mean value theorem -/

/-- The mean value theorem for `twistedPoly`:
`∫_{-T}^{T} |Y⁻¹ ∑ c(w) e(hw/k) w^{it}|² ≤ Y⁻² (2T + 8N(1 + log N)) ∑ |c(w)|²`, `N = ⌊2Y⌋`,
for `Y ≥ 1` and `T ≥ 0`. -/
theorem integral_norm_twistedPoly_sq_le {Y : ℝ} (hY : 1 ≤ Y) (c : ℕ → ℂ) (h : ℤ) (k : ℕ)
    {T : ℝ} (hT : 0 ≤ T) :
    ∫ t in -T..T, ‖twistedPoly Y c h k t‖ ^ 2 ≤
      (Y ^ 2)⁻¹ * ((T - -T + 8 * ⌊2 * Y⌋₊ * (1 + Real.log ⌊2 * Y⌋₊)) *
        ∑ w ∈ Icc ⌈Y⌉₊ ⌊2 * Y⌋₊, ‖c w‖ ^ 2) := by
  set N := ⌊2 * Y⌋₊
  set c' : ℕ → ℂ := fun w => if w ∈ Icc ⌈Y⌉₊ N then
    c w * Complex.exp (2 * Real.pi * Complex.I * (h * w / k : ℝ)) else 0 with hc'
  have hsub : Icc ⌈Y⌉₊ N ⊆ Icc 1 N := by
    intro w hw
    rw [mem_Icc] at hw ⊢
    exact ⟨le_trans (Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 <| by linarith).ne') hw.1, hw.2⟩
  have hpoly : ∀ t : ℝ, twistedPoly Y c h k t =
      (Y : ℂ)⁻¹ * ∑ w ∈ Icc 1 N, c' w * (w : ℂ) ^ ((t : ℂ) * Complex.I) := by
    intro t
    unfold twistedPoly
    congr 1
    rw [← sum_subset hsub fun w _ hw => by simp only [hc', ite_eq_right hw, zero_mul]]
    exact sum_congr rfl fun w hw => by simp only [hc', ite_eq_left hw]
  have hsq : ∀ t : ℝ, ‖twistedPoly Y c h k t‖ ^ 2 =
      (Y ^ 2)⁻¹ * ‖∑ w ∈ Icc 1 N, c' w * (w : ℂ) ^ ((t : ℂ) * Complex.I)‖ ^ 2 := by
    intro t
    rw [hpoly, norm_mul, mul_pow, norm_inv, Complex.norm_real, Real.norm_of_nonneg
      <| by linarith, inv_pow]
  simp only [hsq]
  rw [intervalIntegral.integral_const_mul]
  refine mul_le_mul_of_nonneg_left ?_ <| by positivity
  refine OneSided.integral_norm_dirichlet_sq_le N c' (-T) T |>.trans ?_
  refine mul_le_mul_of_nonneg_left ?_ <| add_nonneg (by linarith) <| mul_nonneg (by positivity) <| by
    have := Real.log_natCast_nonneg N
    linarith
  rw [← sum_subset hsub fun w _ hw => by simp only [hc', ite_eq_right hw, norm_zero,
    ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]]
  refine sum_le_sum fun w hw => ?_
  simp only [hc', ite_eq_left hw, norm_mul, Complex.norm_exp]
  simp

/-! ### Growth facts -/

/-- Eventually `K₀ + C_N log T ≤ T`: the number of inert bands is at most `T`. -/
theorem eventually_inert_le (K₀ : ℕ) (CN : ℝ) :
    ∀ᶠ x : ℝ in atTop,
      (K₀ : ℝ) + CN * Real.log (Real.log <| Real.log x) ≤ Real.log (Real.log x) := by
  have hT := Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  have hε : (0 : ℝ) < 1 / (2 * (|CN| + 1)) := by positivity
  filter_upwards [hT.eventually_ge_atTop (2 * K₀ + 1),
    hT.eventually (Real.isLittleO_log_id_atTop.bound hε)] with x h₁ h₂
  simp only [Function.comp_apply, id] at h₁ h₂
  set T := Real.log <| Real.log x
  have hT0 : 0 < T := by have := Nat.cast_nonneg (α := ℝ) K₀; linarith
  rw [Real.norm_of_nonneg hT0.le] at h₂
  have h₃ : CN * Real.log T ≤ |CN| * ‖Real.log T‖ := by
    rw [← Real.norm_eq_abs, ← norm_mul]
    exact Real.le_norm_self _
  have h₄ : |CN| * ‖Real.log T‖ ≤ |CN| * (1 / (2 * (|CN| + 1)) * T) :=
    mul_le_mul_of_nonneg_left h₂ <| abs_nonneg _
  have h₅ : |CN| * (1 / (2 * (|CN| + 1)) * T) ≤ T / 2 := by
    rw [show |CN| * (1 / (2 * (|CN| + 1)) * T) = |CN| / (|CN| + 1) * (T / 2) by
      field_simp]
    have : |CN| / (|CN| + 1) ≤ 1 := by
      rw [div_le_one <| by positivity]
      linarith
    nlinarith
  linarith

/-- Eventually `2 T²⁰ / c ≤ L`: the slot primes `> x^{c/T²⁰}` dividing `n ≤ x²` number at
most `L`. -/
theorem eventually_slot_ratio_le {c : ℝ} (hc : 0 < c) :
    ∀ᶠ x : ℝ in atTop, 2 / (c / Real.log (Real.log x) ^ 20) ≤ Real.log x := by
  filter_upwards [(isLittleO_log_rpow_rpow_atTop 20 one_pos |>.comp_tendsto
      Real.tendsto_log_atTop).bound (half_pos hc),
    Real.tendsto_log_atTop.eventually_gt_atTop 1] with x h₁ hL
  simp only [Function.comp_apply] at h₁
  set L := Real.log x
  have hL0 : 0 < L := by linarith
  rw [Real.norm_of_nonneg <| Real.rpow_nonneg (Real.log_pos hL).le _, Real.norm_of_nonneg
    <| Real.rpow_nonneg hL0.le _, show Real.log L ^ᵣ 20 = Real.log L ^ 20 by
      rw [show (20 : ℝ) = ((20 : ℕ) : ℝ) by norm_num, Real.rpow_natCast], Real.rpow_one] at h₁
  rw [div_div_eq_mul_div, div_le_iff₀ hc]
  linarith

/-- Eventually `2 exp(L^{0.47}) ≤ x`. -/
theorem eventually_two_exp_le :
    ∀ᶠ x : ℝ in atTop, 2 * Real.exp (Real.log x ^ᵣ 0.47) ≤ x := by
  filter_upwards [(tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 0.53) |>.comp
      Real.tendsto_log_atTop).eventually_ge_atTop 2,
    Real.tendsto_log_atTop.eventually_ge_atTop 2, eventually_gt_atTop 0] with x h₁ hL hx
  simp only [Function.comp_apply] at h₁
  set L := Real.log x
  have hL0 : 0 < L := by linarith
  have hsplit : L ^ᵣ 0.47 * L ^ᵣ 0.53 = L := by
    rw [← Real.rpow_add hL0]; norm_num
  have h47 : 0 < L ^ᵣ 0.47 := Real.rpow_pos_of_pos hL0 _
  have hhalf : L ^ᵣ 0.47 ≤ L / 2 := by nlinarith
  have hlog2 : Real.log 2 ≤ L / 2 := by
    have := Real.log_two_lt_d9
    linarith
  calc _ = Real.exp (Real.log 2 + L ^ᵣ 0.47) := by
        rw [Real.exp_add, Real.exp_log <| by norm_num]
    _ ≤ Real.exp L := Real.exp_le_exp.2 <| by linarith
    _ = x := Real.exp_log hx

end Erdos408.TwoSided.FactorAux
