module

public import Erdos408.OneSided.Analysis.Divisor
public import Erdos408.TwoSided.Graph.Restore.Core
public import Erdos408.TwoSided.Graph.Restore.General

/-!
# Lemma G5 at scale `x`

The size of the constants of `norm_physSum_sub_stripSum_le` for groups as in (6.1)
(`blueprint/two_sided_correlation.md` §4.4, U1, U9–U11): with `s_P ≤ 2 C₀ T`,

* `Λ(n) ≤ (q₀^{-M} c_q)^{s_P} ≤ L^{O(1)}`, from `q₀^z z^t ≤ t!/log(1/q₀)^t` (U9);
* `T = ∏_g V_g^{-t_g} ≤ max(1, 1/v₋)^{(m₀+1) s_P} ≤ L^{O(1)}`;
* `ω(n) ≤ log₂ n` (U11), `μ_g(p) ≤ e^{-L^{0.27}}/v₋` (U1), `D_R D_C ≤ e^{J s_P L^{0.46}}`
  (U10), and `∑_{w ≤ x²} 1/w ≤ 1 + 2L`.

The result (`exists_eventually_norm_physSum_sub_stripSum_le`) is G5 for every pattern with
`|C g| ≤ m₀`: the error is `κ_K L^{C_r} e^{-L^{0.27}}`.
-/

@[expose] public section

namespace Erdos408.TwoSided.Restore

open Finset Filter

variable {ι : Type} [Fintype ι] [DecidableEq ι] {J : ℕ}

/-! ### The list weights -/

/-- `q₀^z z^t ≤ t! / log(1/q₀)^t`. -/
private lemma pow_mul_pow_le {q₀ } (hq₀ : 0 < q₀) (hq₀₁ : q₀ < 1) (z t : ℕ) :
    q₀ ^ z * (z : ℝ) ^ t ≤ t.factorial / Real.log q₀⁻¹ ^ t := by
  set θ := Real.log q₀⁻¹
  have hθ := Real.log_pos (one_lt_inv_iff₀.2 ⟨hq₀, hq₀₁⟩)
  have h := Real.pow_div_factorial_le_exp _ (mul_nonneg hθ.le (Nat.cast_nonneg z)) t
  rw [show q₀ ^ z = Real.exp (-(θ * z)) by
      rw [← Real.exp_log (pow_pos hq₀ z), Real.log_pow]
      simp only [θ, Real.log_inv]
      ring_nf, le_div_iff₀ (pow_pos hθ t)]
  rw [div_le_iff₀ (by positivity), mul_pow] at h
  calc _
      = _ := by ring
    _ ≤ _ :=
        mul_le_mul_of_nonneg_left h (Real.exp_pos _).le
    _ = t.factorial := by
        rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]

/-- The per-group constant `c_q = (m₀ + 1)! max(1, 1/log(1/q₀))^{m₀+1}` of U9. -/
noncomputable def listConst (q₀) (m₀)  :=
  (m₀ + 1).factorial * max 1 (Real.log q₀⁻¹)⁻¹ ^ (m₀ + 1)

/-- **U9 for the list weights.** `Λ(n) ≤ (q₀^{-M} c_q)^{s_P}`. -/
lemma listWeight_le {P : ι → Finset ℕ} {q₀ : ℝ} (hq₀ : 0 < q₀) (hq₀₁ : q₀ < 1)
    {C : ι → Finset (Fin J)} {m₀ } (hC : ∀ g, (C g).card ≤ m₀) (n) :
    listWeight P q₀ C n ≤ (q₀⁻¹ ^ (J + 1) * listConst q₀ m₀) ^ Fintype.card ι := by
  set θ := Real.log q₀⁻¹
  have hθ : 0 < θ := Real.log_pos (one_lt_inv_iff₀.2 ⟨hq₀, hq₀₁⟩)
  unfold listWeight
  rw [show q₀ ^ ((groupPrimeCount P n : ℤ) - ((J + 1) * Fintype.card ι : ℕ)) = (∏ g, q₀ ^ primeCount (P g) n) * (q₀⁻¹ ^ (J + 1)) ^ Fintype.card ι by
      rw [zpow_sub₀ hq₀.ne', zpow_natCast, zpow_natCast, div_eq_mul_inv, pow_mul, ← inv_pow,
        ← inv_pow, groupPrimeCount, prod_pow_eq_pow_sum]]
  calc _
      ≤ (∏ g, q₀ ^ primeCount (P g) n) * (q₀⁻¹ ^ (J + 1)) ^ Fintype.card ι *
          ∏ g, (primeCount (P g) n : ℝ) ^ (unsharedSlots C g).card := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact_mod_cast by
            unfold listCount
            calc _ ≤ (Fintype.piFinset fun g => Fintype.piFinset fun j =>
                  if j ∈ unsharedSlots C g then (P g).filter (· ∣ n) else {1}).card := by
                  refine card_le_card fun l hl => ?_
                  obtain ⟨hl, hdvd⟩ := mem_filter.1 hl
                  refine Fintype.mem_piFinset.2 fun g => Fintype.mem_piFinset.2 fun j => ?_
                  by_cases hj : j ∈ unsharedSlots C g
                  · rw [ite_eq_left hj]
                    exact mem_filter.2 ⟨mem_of_mem_unsharedLists hl hj, hdvd g j hj⟩
                  · rw [ite_eq_right hj, eq_one_of_mem_unsharedLists hl hj]
                    exact mem_singleton_self 1
              _ = _ := by
                  rw [Fintype.card_piFinset]
                  refine prod_congr rfl fun g _ => ?_
                  rw [Fintype.card_piFinset]
                  have : ∀ j, (if j ∈ unsharedSlots C g then (P g).filter (· ∣ n) else {1}).card =
                      if j ∈ unsharedSlots C g then primeCount (P g) n else 1 := fun j => by
                    split_ifs <;> simp [primeCount]
                  simp_rw [this]
                  simp
    _ = ∏ g, q₀⁻¹ ^ (J + 1) * (q₀ ^ primeCount (P g) n *
          (primeCount (P g) n : ℝ) ^ (unsharedSlots C g).card) := by
        rw [prod_mul_distrib, prod_mul_distrib, prod_const, card_univ]
        ring
    _ ≤ _ :=
        Finset.prod_le_prod₀ (fun g _ => by positivity) fun g _ =>
          mul_le_mul_of_nonneg_left ((show ∀ g, q₀ ^ primeCount (P g) n * primeCount (P g) n ^ (unsharedSlots C g).card ≤ listConst q₀ m₀ by
              intro g
              have ht : (unsharedSlots C g).card ≤ m₀ + 1 := by rw [card_unsharedSlots]; grind
              refine (pow_mul_pow_le hq₀ hq₀₁ _ _).trans ?_
              unfold listConst
              rw [div_eq_mul_inv, ← inv_pow]
              refine mul_le_mul (by exact_mod_cast Nat.factorial_le ht) ?_ (by positivity)
                (by positivity)
              calc _ ≤ _ :=
                    pow_le_pow_left₀ (inv_nonneg.2 hθ.le) (le_max_right _ _) _
                _ ≤ _ := pow_le_pow_right₀ (le_max_left _ _) ht) g) (by positivity)
    _ = _ := by simp

/-! ### Lemma G5 at scale `x` -/

/-! ### Prime factors, masses and edges -/

/-- The eventual conditions on `x`: `L ≥ 10`, `A T ≤ L`, `log κ + J A T L^{0.46} ≤ L` and
`K₁ ≤ L`. -/
lemma eventually_restore_scale (A κ K₁) (J : ℕ) :
    ∀ᶠ x : ℝ in atTop, 10 ≤ Real.log x ∧ A * Real.log (Real.log x) ≤ Real.log x ∧
      Real.log κ + J * A * Real.log (Real.log x) * Real.log x ^ (0.46 : ℝ) ≤ Real.log x ∧
      K₁ ≤ Real.log x := by
  set c := |J * A| * 25 + |Real.log κ| + |A| * 25 + 1
  filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop 10,
    Real.tendsto_log_atTop.eventually_ge_atTop (c ^ 2),
    Real.tendsto_log_atTop.eventually_ge_atTop K₁] with x h₁ h₂ h₃
  set L := Real.log x
  have hL0 : 0 < L := by linarith
  have hc1 : 1 ≤ c := by
    grind
  -- `T ≤ 25 L^{0.04}` and `L^{1/2} ≥ c`
  have hT : Real.log L ≤ 25 * L ^ (0.04 : ℝ) := by
    have := Real.log_le_rpow_div hL0.le (by norm_num : (0 : ℝ) < 0.04)
    calc _ ≤ _ := this
      _ = _ := by ring
  have hT0 : 0 ≤ Real.log L := Real.log_nonneg (by linarith)
  have hsq : c ≤ L ^ (1 / 2 : ℝ) := by
    rwa [← Real.sqrt_eq_rpow, Real.le_sqrt (by linarith) hL0.le]
  have hhalf : L ^ (1 / 2 : ℝ) * L ^ (1 / 2 : ℝ) = L := by
    rw [← Real.rpow_add hL0]; norm_num
  have h04 : L ^ (0.04 : ℝ) ≤ L ^ (1 / 2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have h50 : L ^ (0.04 : ℝ) * L ^ (0.46 : ℝ) = L ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_add hL0]; norm_num
  have hhalf1 : 1 ≤ L ^ (1 / 2 : ℝ) := by grind
  refine ⟨h₁, ?_, ?_, h₃⟩
  · calc _ ≤ _ := mul_le_mul_of_nonneg_right (le_abs_self A) hT0
      _ ≤ |A| * (25 * L ^ (1 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_left (hT.trans (by linarith)) (abs_nonneg A)
      _ ≤ c * L ^ (1 / 2 : ℝ) := by
          have : |A| * 25 ≤ c := by
            grind
          nlinarith
      _ ≤ L ^ (1 / 2 : ℝ) * L ^ (1 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_right hsq (Real.rpow_nonneg hL0.le _)
      _ = L := hhalf
  · have hJA : J * A * Real.log L * L ^ (0.46 : ℝ) ≤ |J * A| * 25 * L ^ (1 / 2 : ℝ) := by
      calc J * A * Real.log L * L ^ (0.46 : ℝ)
          ≤ |J * A| * Real.log L * L ^ (0.46 : ℝ) := by
            gcongr
            exact le_abs_self _
        _ ≤ |J * A| * (25 * L ^ (0.04 : ℝ)) * L ^ (0.46 : ℝ) := by gcongr
        _ = _ := by grind
    have hκ' : Real.log κ ≤ |Real.log κ| * L ^ (1 / 2 : ℝ) :=
      (le_abs_self _).trans (le_mul_of_one_le_right (abs_nonneg _) hhalf1)
    calc _
        ≤ (|J * A| * 25 + |Real.log κ|) * L ^ (1 / 2 : ℝ) := by nlinarith
      _ ≤ c * L ^ (1 / 2 : ℝ) := by
          gcongr
          grind
      _ ≤ _ :=
          mul_le_mul_of_nonneg_right hsq (Real.rpow_nonneg hL0.le _)
      _ = L := hhalf

/-- **U10 at scale `x`.** `D_R D_C ≤ x/κ` once `log κ + J A T L^{0.46} ≤ L` and
`s_P ≤ A T`. -/
lemma sharedProduct_mul_slotProduct_le_of_scale {x κ A } (hx0 : 0 < x) (hκ : 1 < κ)
    {P : ι → Finset ℕ} (hP : ∀ g, ∀ p ∈ P g, (p : ℝ) ≤ Real.exp (Real.log x ^ (0.46 : ℝ)))
    (hs : Fintype.card ι ≤ A * Real.log (Real.log x))
    (hκT : Real.log κ + J * A * Real.log (Real.log x) * Real.log x ^ (0.46 : ℝ) ≤
      Real.log x)
    {C : ι → Finset (Fin J)} {s a : ι → Fin J → ℕ} (hs' : s ∈ auxLabels P (sharedSlots C))
    (ha : a ∈ auxLabels P C) :
    (sharedProduct C s : ℝ) * slotProduct C a ≤ x / κ := by
  set L := Real.log x
  set E := Real.exp (L ^ (0.46 : ℝ))
  have hL46 : 0 ≤ L ^ (0.46 : ℝ) := by
    rcases le_or_gt 0 L with hL | hL
    · positivity
    · rw [Real.rpow_def_of_neg hL]
      exact mul_nonneg (Real.exp_pos _).le (by
        have := Real.cos_nonneg_of_mem_Icc (x := 0.46 * Real.pi) ⟨by nlinarith [Real.pi_pos],
          by nlinarith [Real.pi_pos]⟩
        exact this)
  have hEJ : κ * E ^ (J * Fintype.card ι) ≤ x := by
    rw [← Real.exp_log (by linarith : 0 < κ), ← Real.exp_nat_mul, ← Real.exp_add,
      ← Real.exp_log hx0, Real.exp_le_exp]
    have : ((J * Fintype.card ι : ℕ) : ℝ) * L ^ (0.46 : ℝ) ≤
        J * A * Real.log L * L ^ (0.46 : ℝ) := by
      push_cast
      rw [mul_assoc (J : ℝ) A]
      gcongr
    linarith
  rw [le_div_iff₀ (by linarith)]
  have := show (sharedProduct C s : ℝ) * slotProduct C a ≤ E ^ (J * Fintype.card ι) by
      unfold sharedProduct slotProduct
      push_cast
      rw [← prod_mul_distrib, pow_mul, ← card_univ, ← prod_const]
      refine Finset.prod_le_prod₀ (fun g _ => by positivity) fun g _ => ?_
      have hJ : (sharedSlots C g).card + (C g).card = J := by
        rw [sharedSlots, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
        have : (C g).card ≤ J := by simpa using card_le_univ (C g)
        omega
      rw [show E ^ J = E ^ (sharedSlots C g).card * E ^ (C g).card by grind,
        ← prod_const, ← prod_const]
      exact mul_le_mul (Finset.prod_le_prod₀ (fun i _ => by positivity) fun i hi =>
          hP g _ (mem_of_mem_sharedLabels hs' (by simpa [sharedSlots] using hi)))
        (Finset.prod_le_prod₀ (fun i _ => by positivity) fun i hi => hP g _ ((show ∀ g, ∀ i ∈ C g, a g i ∈ P g from fun g i hi => by
              have := mem_auxLabels.1 ha g i
              grind) g i hi))
        (by positivity) (prod_nonneg fun _ _ => by positivity)
  nlinarith

omit [DecidableEq ι] in
/-- **U11 at scale `x`.** `ω(m) ≤ 3L` for `1 ≤ m ≤ 2x²`, once `L ≥ 10`. -/
lemma groupPrimeCount_le_of_scale {P : ι → Finset ℕ} (hprime : ∀ g, ∀ p ∈ P g, p.Prime)
    (hdisj : ∀ g h, g ≠ h → Disjoint (P g) (P h)) {x } (hx0 : 0 < x)
    (hL10 : 10 ≤ Real.log x) {m : ℕ} (hm1 : 1 ≤ m) (hm : m ≤ 2 * x ^ 2) :
    (groupPrimeCount P m : ℝ) ≤ 3 * Real.log x := by
  have h := show (groupPrimeCount P m : ℝ) * Real.log 2 ≤ Real.log m by
      set S := (univ.biUnion P).filter (· ∣ m)
      have hprime' : ∀ p ∈ S, p.Prime := by grind
      rw [show groupPrimeCount P m = S.card by
          unfold groupPrimeCount primeCount
          rw [show S = univ.biUnion fun g => (P g).filter (· ∣ m) from filter_biUnion _ _ _,
            card_biUnion]
          intro g _ h _ hgh
          exact disjoint_filter_filter (hdisj g h hgh), ← Real.log_pow]
      exact Real.log_le_log (by positivity) (by exact_mod_cast by exact_mod_cast (by
          calc _ ≤ _ :=
                pow_card_le_prod S (fun p => p) 2 fun p hp => (hprime' p hp).two_le
            _ ≤ m := Nat.le_of_dvd (by omega) (prod_primes_dvd m (fun p hp => (hprime' p hp).prime) fun p hp => (mem_filter.1 hp).2)))
  have hlog2 : 0.69 < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  have hlm : Real.log m ≤ Real.log 2 + 2 * Real.log x := by
    calc _ ≤ _ := Real.log_le_log (by exact_mod_cast hm1) hm
      _ = _ := by
          rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]; push_cast; ring
  nlinarith

/-- The final arithmetic of G5:
`2 (T² κ_K M₀ L L^{B₀} Λ²) H (e^{-L^{0.27}}/v₋ · Z) ≤ κ_K L^{2c_T + 2c_Λ + B₀ + 4} e^{-L^{0.27}}`
for `T ≤ L^{c_T}`, `Λ ≤ L^{c_Λ}`, `H ≤ 3L`, `Z ≤ Q L` and `6 |M₀| Q / v₋ ≤ L`. -/
lemma restore_final_le {L κK M₀ B₀ cT cΛ vlo Q Tm Λ H Z Y : ℝ} (hL : 1 ≤ L) (hκK : 0 ≤ κK)
    (hM₀ : 0 ≤ M₀) (hvlo : 0 < vlo) (hY : 0 < Y) (hTm0 : 0 ≤ Tm) (hTm : Tm ≤ L ^ cT)
    (hΛ0 : 0 ≤ Λ) (hΛ : Λ ≤ L ^ cΛ) (hH0 : 0 ≤ H) (hH : H ≤ 3 * L) (hZ0 : 0 ≤ Z)
    (hZ : Z ≤ Q * L) (hQ0 : 0 ≤ Q) (hK₁ : 6 * |M₀| * Q / vlo ≤ L) :
    2 * (Tm ^ 2 * κK * M₀ * L * L ^ B₀ * Λ ^ 2) * H * (Y / vlo * Z) ≤
      κK * L ^ (2 * cT + 2 * cΛ + B₀ + 4) * Y := by
  have hL0 : 0 < L := by linarith
  have hQ : 0 ≤ Q * L := hZ0.trans hZ
  have hX : Tm ^ 2 * κK * M₀ * L * L ^ B₀ * Λ ^ 2 ≤
      (L ^ cT) ^ 2 * κK * M₀ * L * L ^ B₀ * (L ^ cΛ) ^ 2 := by
    gcongr
  have hX'0 : 0 ≤ (L ^ cT) ^ 2 * κK * M₀ * L * L ^ B₀ * (L ^ cΛ) ^ 2 := by positivity
  have hpow : ∀ c : ℝ, L ^ (2 * cT + 2 * cΛ + B₀ + c) =
      L ^ cT * L ^ cT * (L ^ cΛ * L ^ cΛ) * L ^ B₀ * L ^ c := fun c => by
    rw [show 2 * cT + 2 * cΛ + B₀ + c = cT + cT + (cΛ + cΛ) + B₀ + c by ring]
    simp only [Real.rpow_add hL0]
  calc _ ≤ 2 * ((L ^ cT) ^ 2 * κK * M₀ * L * L ^ B₀ * (L ^ cΛ) ^ 2) * (3 * L) *
        (Y / vlo * (Q * L)) := by
        gcongr
    _ = κK * Y * (L ^ (2 * cT + 2 * cΛ + B₀ + 3) * (6 * M₀ * Q / vlo)) := by
        rw [hpow, show (3 : ℝ) = 1 + 1 + 1 by norm_num]
        simp only [Real.rpow_add hL0, Real.rpow_one]
        field_simp
        ring
    _ ≤ κK * Y * (L ^ (2 * cT + 2 * cΛ + B₀ + 3) * L) := by
        gcongr
        refine le_trans ?_ hK₁
        have := le_abs_self M₀
        gcongr
    _ = κK * L ^ (2 * cT + 2 * cΛ + B₀ + 4) * Y := by
        rw [hpow, hpow, show (4 : ℝ) = 3 + 1 by norm_num, Real.rpow_add hL0 3 1,
          Real.rpow_one]
        ring

/-- **Lemma G5 at a large scale `x`.** The explicit bound of `norm_physSum_sub_stripSum_le`,
evaluated: the error is `κ_K L^{2c_T + 2c_Λ + B₀ + 4} e^{-L^{0.27}}`. -/
theorem norm_physSum_sub_stripSum_le_of_scale {q₀ c₀ C₀ vlo vhi B₀ κ M₀ x : ℝ} (hq₀ : 0 < q₀)
    (hq₀₁ : q₀ < 1) (hvlo : 0 < vlo) (hκ : 1 < κ) {m₀ : ℕ} (hx0 : 0 < x)
    (hL10 : 10 ≤ Real.log x)
    (hAT : 2 * |C₀| * Real.log (Real.log x) ≤ Real.log x)
    (hκT : Real.log κ + J * (2 * |C₀|) * Real.log (Real.log x) * Real.log x ^ (0.46 : ℝ) ≤
      Real.log x)
    (hK₁ : 6 * |M₀| * (J ^ 2 + 6 * J + J * m₀ + 3 * m₀) / vlo ≤ Real.log x)
    {P : ι → Finset ℕ} {big } (hadm : GroupAdmissible c₀ C₀ vlo vhi x P big)
    {C : ι → Finset (Fin J)} (hC : ∀ g, (C g).card ≤ m₀)
    {K : (ι → Fin (J + 1) → ℕ) → (ι → Fin (J + 1) → ℕ) → (ι → Fin J → ℕ) → ℂ} {κK }
    (hK : ∀ p p' a, ‖K p p' a‖ ≤ κK) (hKpad : ∀ p p' a, K p p' a = K (pad C p) (pad C p') a)
    {F G } {Ψ } (hF : ∀ n : ℕ, 1 ≤ n → n ≤ x ^ 3 → |F n| ≤ Real.log x)
    (hFinv : ∀ p ∈ Finset.univ.biUnion P, ∀ n, F (p * n) = F n)
    (hG : CoreAdmissible B₀ x P G) (hΨ : ∀ y, |Ψ y| ≤ M₀)
    (hsupp : ∀ y, Ψ y ≠ 0 → κ⁻¹ ≤ y ∧ y ≤ κ) :
    ‖physSum x q₀ P C K F G Ψ - stripSum x q₀ P C K F G Ψ‖ ≤
      κK * Real.log x ^ (2 * (2 * |C₀| * Real.log (max 1 vlo⁻¹ ^ (m₀ + 1))) +
        2 * (2 * |C₀| * Real.log (q₀⁻¹ ^ (J + 1) * listConst q₀ m₀)) + B₀ + 4) *
        Real.exp (-Real.log x ^ (0.27 : ℝ)) := by
  have hL1 : 1 ≤ Real.log x := by linarith
  have hL0 : 0 < Real.log x := by linarith
  have hx1 : 1 ≤ x := by
    by_contra h
    have : Real.log x ≤ 0 := Real.log_nonpos hx0.le (by linarith)
    linarith
  obtain ⟨hdisj, hP, hV, hs⟩ := groupAdmissible_facts hL1 hadm
  have hprime : ∀ g, ∀ p ∈ P g, p.Prime := by grind
  have hV0 : ∀ g, 0 < harmonicMass (P g) := by grind
  have hT0 : 0 ≤ Real.log (Real.log x) := Real.log_nonneg hL1
  have hs' : (Fintype.card ι : ℝ) ≤ 2 * |C₀| * Real.log (Real.log x) := by
    refine hs.trans (mul_le_mul_of_nonneg_right ?_ hT0)
    grind
  have hsL := hs'.trans hAT
  have hedge : ∀ s' ∈ auxLabels P (sharedSlots C), ∀ a ∈ auxLabels P C,
      sharedProduct C s' * slotProduct C a ≤ x / κ := by grind [sharedProduct_mul_slotProduct_le_of_scale]
  have hDC : ∀ a ∈ auxLabels P C, slotProduct C a ≤ x / κ := by
    intro a ha
    obtain ⟨s₀, hs₀⟩ := show (auxLabels P (sharedSlots C)).Nonempty by
        refine ⟨fun g i => if i ∈ C g then 1 else ((show ∀ g, (P g).Nonempty from fun g => by
              by_contra h
              rw [not_nonempty_iff_eq_empty] at h
              have := hV0 g
              rw [h, harmonicMass, sum_empty] at this
              grind) g).choose, mem_auxLabels.2 fun g i => ?_⟩
        by_cases hi : i ∈ C g
        · rw [ite_eq_right (by simp [sharedSlots, hi]), ite_eq_left hi]
          exact mem_singleton_self 1
        · rw [ite_eq_left (by simp [sharedSlots, hi]), ite_eq_right hi]
          grind
    have h1 : (1 : ℝ) ≤ sharedProduct C s₀ := by
      exact_mod_cast sharedProduct_pos hprime hs₀
    have := hedge s₀ hs₀ a ha
    have h0 : (0 : ℝ) ≤ slotProduct C a := Nat.cast_nonneg _
    nlinarith
  have hxκ : x / κ ≤ x ^ 2 := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  have hmain := norm_physSum_sub_stripSum_le hprime hdisj hV0 hq₀ hq₀₁.le hC hK hKpad hΨ
    hL0.le (fun n hn hnN => by
          refine hF n hn ?_
          have : (n : ℝ) ≤ x ^ 2 := (Nat.le_floor_iff (by positivity)).1 hnN
          nlinarith) hFinv (fun n => by
          rw [abs_of_nonneg (hG.2 n).1]
          exact (hG.2 n).2) (by
              intro p hp n
              rcases Nat.eq_zero_or_pos n with rfl | hn
              · simp
              obtain ⟨g, -, hpg⟩ := mem_biUnion.1 hp
              have hpr := hprime g p hpg
              rw [hG.1 (p * n), hG.1 n]
              congr 1
              refine Nat.eq_of_factorization_eq (stripPrimes_ne_zero _ _) (stripPrimes_ne_zero _ _)
                fun r => ?_
              rw [factorization_stripPrimes, factorization_stripPrimes, Finsupp.filter_apply,
                Finsupp.filter_apply, Nat.factorization_mul hpr.ne_zero hn.ne']
              by_cases hr : r ∈ Finset.univ.biUnion P
              · grind
              · simp [hr, Nat.Prime.factorization hpr, (show r ≠ p by grind).symm])
    (by positivity) (show ∀ g, ∀ p ∈ P g, (harmonicMass (P g) * p)⁻¹ ≤ Real.exp (-Real.log x ^ (0.27 : ℝ)) / vlo by
        intro g p hp
        have hp₁ := (hP g p hp).2.1
        rw [Real.exp_neg, div_eq_mul_inv, ← mul_inv]
        exact inv_anti₀ (by positivity) (mul_le_mul (hV g) hp₁ (Real.exp_pos _).le (hV0 g).le)
          |>.trans_eq (by ring))
    (listWeight_le hq₀ hq₀₁ hC) (by
        intro w hw
        obtain ⟨hw₁, hwN⟩ := mem_Icc.1 hw
        have hw' : (w : ℝ) ≤ x ^ 2 := (Nat.le_floor_iff (by positivity)).1 hwN
        exact groupPrimeCount_le_of_scale hprime hdisj hx0 hL10 hw₁ (by nlinarith)) (by
        intro a ha w hw
        obtain ⟨hw₁, hwN⟩ := mem_Icc.1 hw
        have hw' : (w : ℝ) ≤ x ^ 2 := (Nat.le_floor_iff (by positivity)).1 hwN
        grind [groupPrimeCount_le_of_scale]) (fun a ha s' hs₁ w hψ => by
            have hDC0 : (0 : ℝ) < Erdos408.slotProduct C a := by
              by_contra h
              have : (Erdos408.slotProduct C a : ℝ) = 0 := by grind
              rw [this, mul_zero, div_zero] at hψ
              have := (hsupp 0 hψ).1
              have : 0 < κ⁻¹ := by positivity
              linarith
            have hw := (hsupp _ hψ).2
            rw [div_le_iff₀ (by positivity)] at hw
            refine Nat.le_floor ?_
            push_cast
            calc _ ≤ _ := mul_le_mul_of_nonneg_left hw (Nat.cast_nonneg _)
              _ = κ * x * (Erdos408.TwoSided.Restore.sharedProduct C s' * Erdos408.slotProduct C a) := by ring
              _ ≤ _ := mul_le_mul_of_nonneg_left (hedge s' hs₁ a ha) (by positivity)
              _ = x ^ 2 := by field_simp)
  refine hmain.trans ?_
  have hbΛ : 1 ≤ q₀⁻¹ ^ (J + 1) * listConst q₀ m₀ := one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ (one_le_inv_iff₀.2 ⟨hq₀, hq₀₁.le⟩)) (by
        unfold listConst
        have h₁ : (1 : ℝ) ≤ (m₀ + 1).factorial := Nat.one_le_cast.2 (Nat.factorial_pos _)
        have h₂ : (1 : ℝ) ≤ max 1 (Real.log q₀⁻¹)⁻¹ ^ (m₀ + 1) := one_le_pow₀ (le_max_left _ _)
        nlinarith)
  have hbT : 1 ≤ max 1 vlo⁻¹ ^ (m₀ + 1) := one_le_pow₀ (le_max_left _ _)
  have hκK : 0 ≤ κK := (norm_nonneg _).trans (hK (fun _ _ => 0) (fun _ _ => 0) fun _ _ => 0)
  have hM₀ : 0 ≤ M₀ := (abs_nonneg _).trans (hΨ 0)
  have hharm : ∑ w ∈ Icc 1 ⌊x ^ 2⌋₊, (1 : ℝ) / w ≤ 3 * Real.log x := by
    have h := OneSided.sum_Icc_inv_le ⌊x ^ 2⌋₊
    simp only [one_div]
    have hN : Real.log ⌊x ^ 2⌋₊ ≤ 2 * Real.log x := by
      rcases Nat.eq_zero_or_pos ⌊x ^ 2⌋₊ with hN | hN
      · rw [hN, Nat.cast_zero, Real.log_zero]; linarith
      · calc Real.log ⌊x ^ 2⌋₊ ≤ Real.log (x ^ 2) :=
            Real.log_le_log (by exact_mod_cast hN) (Nat.floor_le (by positivity))
          _ = 2 * Real.log x := by simp
    linarith
  have hcount : (Fintype.card ι : ℝ) * J ^ 2 +
      J * (2 * (3 * Real.log x) + m₀ * Fintype.card ι) + m₀ * (3 * Real.log x) ≤
      (J ^ 2 + 6 * J + J * m₀ + 3 * m₀) * Real.log x := by
    have h0 : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
    have hJ : (0 : ℝ) ≤ J := Nat.cast_nonneg _
    have hm : (0 : ℝ) ≤ m₀ := Nat.cast_nonneg _
    nlinarith [mul_le_mul_of_nonneg_left hsL (sq_nonneg (J : ℝ)),
      mul_le_mul_of_nonneg_left hsL (mul_nonneg hJ hm)]
  exact restore_final_le hL1 hκK hM₀ hvlo (Real.exp_pos _) (targetMass_nonneg hV0 C)
    ((show targetMass P C ≤ (max 1 vlo⁻¹ ^ (m₀ + 1)) ^ Fintype.card ι by
        unfold targetMass
        rw [← card_univ, ← prod_const]
        refine Finset.prod_le_prod₀ (fun g _ => pow_nonneg (inv_nonneg.2 (hvlo.trans_le (hV g)).le) _)
          fun g _ => ?_
        calc _
            ≤ max 1 vlo⁻¹ ^ (unsharedSlots C g).card := by
              refine pow_le_pow_left₀ (inv_nonneg.2 (hvlo.trans_le (hV g)).le) ?_ _
              exact (inv_anti₀ hvlo (hV g)).trans (le_max_right _ _)
          _ ≤ _ := pow_le_pow_right₀ (le_max_left _ _) (by
              rw [card_unsharedSlots]
              grind)).trans (pow_le_rpow_mul_log hbT hL0 hs'))
    (pow_nonneg (by linarith) _) (pow_le_rpow_mul_log hbΛ hL0 hs')
    (sum_nonneg fun w _ => by positivity) hharm (by positivity) hcount (by positivity) hK₁

/-- **Lemma G5 at scale `x`.** For every `m₀, J` there is `C_r` such that, eventually, for
groups as in (6.1), every pattern `C` with `|C g| ≤ m₀`, every kernel `|K| ≤ κ_K` depending
only on the unshared parts, every `F` with `|F| ≤ L` on `[1, x³]` invariant under the active
primes, every clipped core and every `Ψ` with `|Ψ| ≤ M₀` supported in `[κ⁻¹, κ]`, the cutoff
pairing is the stripped correlation up to `κ_K L^{C_r} e^{-L^{0.27}}`. -/
theorem exists_eventually_norm_physSum_sub_stripSum_le (q₀ c₀ C₀ vlo vhi B₀ κ M₀)
    (hq₀ : 0 < q₀) (hq₀₁ : q₀ < 1) (hvlo : 0 < vlo) (hκ : 1 < κ) (m₀ J) :
    ∃ Cr : ℝ, ∀ᶠ x : ℝ in atTop,
      ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (P : ι → Finset ℕ) (big : Finset ι),
        GroupAdmissible c₀ C₀ vlo vhi x P big →
        ∀ (C : ι → Finset (Fin J)), (∀ g, (C g).card ≤ m₀) →
        ∀ (K : (ι → Fin (J + 1) → ℕ) → (ι → Fin (J + 1) → ℕ) → (ι → Fin J → ℕ) → ℂ)
          (κK : ℝ), (∀ p p' a, ‖K p p' a‖ ≤ κK) →
          (∀ p p' a, K p p' a = K (pad C p) (pad C p') a) →
        ∀ (F G : ℕ → ℝ) (Ψ : ℝ → ℝ),
          (∀ n : ℕ, 1 ≤ n → n ≤ x ^ 3 → |F n| ≤ Real.log x) →
          (∀ p ∈ Finset.univ.biUnion P, ∀ n, F (p * n) = F n) →
          CoreAdmissible B₀ x P G → (∀ y, |Ψ y| ≤ M₀) → (∀ y, Ψ y ≠ 0 → κ⁻¹ ≤ y ∧ y ≤ κ) →
          ‖physSum x q₀ P C K F G Ψ - stripSum x q₀ P C K F G Ψ‖ ≤
            κK * Real.log x ^ Cr * Real.exp (-Real.log x ^ (0.27 : ℝ)) := by
  refine ⟨2 * (2 * |C₀| * Real.log (max 1 vlo⁻¹ ^ (m₀ + 1))) +
    2 * (2 * |C₀| * Real.log (q₀⁻¹ ^ (J + 1) * listConst q₀ m₀)) + B₀ + 4, ?_⟩
  filter_upwards [eventually_restore_scale (2 * |C₀|) κ
      (6 * |M₀| * (J ^ 2 + 6 * J + J * m₀ + 3 * m₀) / vlo) J, eventually_gt_atTop 0]
    with x ⟨hL10, hAT, hκT, hK₁⟩ hx0 ι _ _ P big hadm C hC K κK hK hKpad F G Ψ hF hFinv hG
      hΨ hsupp
  exact norm_physSum_sub_stripSum_le_of_scale hq₀ hq₀₁ hvlo hκ hx0 hL10 hAT hκT hK₁ hadm hC
    hK hKpad hF hFinv hG hΨ hsupp
