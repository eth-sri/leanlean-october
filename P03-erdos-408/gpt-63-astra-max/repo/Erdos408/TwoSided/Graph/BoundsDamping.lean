module

public import Erdos408.TwoSided.Setup

/-!
# Counting physical lists

The list counts behind Lemmas G1 and G2a of `blueprint/two_sided_correlation.md` §4.

* `#physicalLists(n) ≤ ∏_g ω_g(n)^M`.
* The labels of a physical list are distinct primes, so their product `Π(p)` divides `n`.
* Over an interval of length at most `Y + 1`,
  `∑_n #lists(n) ∏ V^{-M} ≤ ∑_p (Y/Π(p) + 2) ∏ V^{-M} = Y + 2 ∏_g (|P_g|/V_g)^M`, which is
  (6.12) plus a list count; eventually the list count is at most `√x / 2`.
-/

@[expose] public section

namespace Erdos408.TwoSided.GraphBounds

section
open Filter Finset

/-- There are at most `(b - a)/d + 1` multiples of `d ≥ 1` in `[a, b)`. -/
private theorem card_filter_dvd_Ico_le {a b d : ℕ} (hd : 0 < d) (hab : a ≤ b) :
    (#{n ∈ Ico a b | d ∣ n} : ℝ) ≤ ((b : ℝ) - a) / d + 1 := by
  have hfilt : {n ∈ Ico a b | d ∣ n} = {n ∈ Ico a b | n ≡ 0 [MOD d]} :=
    filter_congr fun n _ => Nat.modEq_zero_iff_dvd.symm
  have h := Nat.Ico_filter_modEq_card a b hd 0
  rw [← hfilt] at h
  have hd' : (0 : ℚ) < d := by exact_mod_cast hd
  have key : ((#{n ∈ Ico a b | d ∣ n} : ℤ) : ℚ) ≤ ((b : ℚ) - a) / d + 1 := by
    rw [h]
    push_cast
    refine max_le ?_ ?_
    · have h₁ := Int.ceil_lt_add_one <| (b : ℚ) / d
      have h₂ := Int.le_ceil <| (a : ℚ) / d
      simp only [sub_zero]
      rw [sub_div]
      linarith
    · have : (0 : ℚ) ≤ ((b : ℚ) - a) / d :=
        div_nonneg (sub_nonneg.2 <| by exact_mod_cast hab) hd'.le
      linarith
  have key' : ((#{n ∈ Ico a b | d ∣ n} : ℕ) : ℚ) ≤ ((b : ℚ) - a) / d + 1 := by
    exact_mod_cast key
  have := Rat.cast_le (K := ℝ) |>.2 key'
  push_cast at this
  exact this

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- `#physicalLists(n) ≤ ∏_g ω_g(n)^M`. -/
theorem card_physicalLists_le (P : ι → Finset ℕ) (M n : ℕ) :
    #(physicalLists P M n) ≤ ∏ g, primeCount (P g) n ^ M := by
  calc _
      ≤ #(Fintype.piFinset fun g => Fintype.piFinset fun _ : Fin M => P g |>.filter (· ∣ n)) := by
        refine card_le_card fun p hp => ?_
        obtain ⟨hp, hdvd⟩ := mem_filter.1 hp
        rw [Fintype.mem_piFinset] at hp ⊢
        intro g
        grind
    _ = _ := by
        simp [Fintype.card_piFinset, primeCount]

/-- The product `Π(p) = ∏_g ∏_i p_{g,i}` of the labels of a list. -/
def listProduct {M : ℕ} (p : ι → Fin M → ℕ) : ℕ :=
  ∏ g, ∏ i, p g i

section
variable {P : ι → Finset ℕ} (hdisj : ∀ g h, g ≠ h → Disjoint (P g) (P h))
  (hprime : ∀ g, ∀ p ∈ P g, p.Prime)
include hdisj hprime

/-- The labels of a physical list are distinct primes dividing `n`, so `Π(p) ∣ n`. -/
theorem listProduct_dvd {M n : ℕ} {p : ι → Fin M → ℕ}
    (hp : p ∈ physicalLists P M n) : listProduct p ∣ n := by
  obtain ⟨hmem, hlist⟩ := mem_filter.1 hp
  have hmem' := fun g i =>
    Fintype.mem_piFinset.1 (Fintype.mem_piFinset.1 hmem g) i
  set e : ι × Fin M → ℕ := fun gi => p gi.1 gi.2
  have hinj : Set.InjOn e (univ : Finset (ι × Fin M)) := by
    rintro ⟨g, i⟩ - ⟨h, j⟩ - hgh
    simp only [e] at hgh
    by_cases hg : g = h
    · grind
    · exact absurd (hmem' h j) <| Finset.disjoint_left.1 (hdisj g h hg) <| hgh ▸ hmem' g i
  rw [show listProduct p = ∏ y ∈ univ.image e, y by
    rw [prod_image hinj, listProduct, ← Fintype.prod_prod_type']]
  refine Finset.prod_primes_dvd n (fun y hy => ?_) fun y hy => ?_
  · obtain ⟨⟨g, i⟩, -, rfl⟩ := mem_image.1 hy
    exact hprime g _ (hmem' g i) |>.prime
  grind

variable (hV : ∀ g, 0 < harmonicMass (P g)) (M : ℕ) {a b : ℕ} (hab : a ≤ b) {Y : ℝ}
  (hba : (b : ℝ) - a ≤ Y + 1)
include hV hab hba

/-- **The physical list sum.** Over `[a, b)` with `b - a ≤ Y + 1`,
`∑_n #lists(n) ∏_g V_g^{-M} ≤ Y + 2 ∏_g (|P_g| V_g⁻¹)^M`: each list `p` is counted at the
multiples of `Π(p)`, and `∑_p 1/Π(p) = ∏_g V_g^M`. -/
theorem sum_card_physicalLists_le :
    ∑ n ∈ Ico a b, (#(physicalLists P M n) : ℝ) * ∏ g, (harmonicMass <| P g)⁻¹ ^ M ≤
      Y + 2 * ∏ g, ((#(P g) : ℝ) * (harmonicMass <| P g)⁻¹) ^ M := by
  set U := Fintype.piFinset fun g => Fintype.piFinset fun _ : Fin M => P g
  set W := ∏ g, (harmonicMass <| P g)⁻¹ ^ M
  have hW : 0 ≤ W := prod_nonneg fun g _ => pow_nonneg (inv_nonneg.2 (hV g).le) _
  have hmemU : ∀ p ∈ U, ∀ g i, p g i ∈ P g := fun p hp g i =>
    Fintype.mem_piFinset.1 (Fintype.mem_piFinset.1 hp g) i
  have hpos : ∀ p ∈ U, 0 < listProduct p := fun p hp =>
    prod_pos fun g _ => prod_pos fun i _ => hprime g _ (hmemU p hp g i) |>.pos
  -- each list is counted at the multiples of its product
  have hA : ∀ n, #(physicalLists P M n) ≤ #{p ∈ U | listProduct p ∣ n} := fun n =>
    card_le_card fun p hp => mem_filter.2 ⟨mem_filter.1 hp |>.1, listProduct_dvd hdisj hprime hp⟩
  have hB : ∑ n ∈ Ico a b, (#{p ∈ U | listProduct p ∣ n} : ℝ) =
      ∑ p ∈ U, (#{n ∈ Ico a b | listProduct p ∣ n} : ℝ) := by
    simp only [card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    exact sum_comm
  have hC : ∀ p ∈ U, (#{n ∈ Ico a b | listProduct p ∣ n} : ℝ) ≤
      Y * ∏ g, ∏ i, ((p g i : ℝ))⁻¹ + 2 := by
    intro p hp
    have hprod : (1 : ℝ) ≤ listProduct p := by exact_mod_cast hpos p hp
    have h := card_filter_dvd_Ico_le (hpos p hp) hab
    have heq : ∏ g, ∏ i, ((p g i : ℝ))⁻¹ = ((listProduct p : ℕ) : ℝ)⁻¹ := by
      simp only [listProduct, Nat.cast_prod, prod_inv_distrib]
    rw [heq]
    have h₁ : ((b : ℝ) - a) / listProduct p ≤ (Y + 1) / listProduct p :=
      div_le_div_of_nonneg_right hba <| by linarith
    have h₂ : (1 : ℝ) / listProduct p ≤ 1 := by rw [div_le_one <| by linarith]; exact hprod
    rw [add_div] at h₁
    rw [← div_eq_mul_inv]
    linarith
  -- `∑_p 1/Π(p) = ∏_g V_g^M` and `#U = ∏_g |P_g|^M`
  have hD : ∑ p ∈ U, ∏ g, ∏ i, ((p g i : ℝ))⁻¹ = ∏ g, harmonicMass (P g) ^ M := by
    refine prod_univ_sum (fun g => Fintype.piFinset fun _ : Fin M => P g)
      (fun g (pg : Fin M → ℕ) => ∏ i, ((pg i : ℝ))⁻¹) |>.symm.trans
      <| prod_congr rfl fun g _ => ?_
    rw [← prod_univ_sum (fun _ : Fin M => P g) fun _ (p : ℕ) => ((p : ℝ))⁻¹, prod_const,
      card_univ, Fintype.card_fin, harmonicMass]
    simp only [one_div]
  have hE : (#U : ℝ) = ∏ g, (#(P g) : ℝ) ^ M := by
    simp [U, Fintype.card_piFinset]
  calc ∑ n ∈ Ico a b, (#(physicalLists P M n) : ℝ) * W
      ≤ ∑ n ∈ Ico a b, (#{p ∈ U | listProduct p ∣ n} : ℝ) * W :=
        sum_le_sum fun n _ => mul_le_mul_of_nonneg_right (by exact_mod_cast hA n) hW
    _ = (∑ p ∈ U, (#{n ∈ Ico a b | listProduct p ∣ n} : ℝ)) * W := by rw [← sum_mul, hB]
    _ ≤ (∑ p ∈ U, (Y * ∏ g, ∏ i, ((p g i : ℝ))⁻¹ + 2)) * W :=
        mul_le_mul_of_nonneg_right (sum_le_sum hC) hW
    _ = Y * ((∏ g, harmonicMass (P g) ^ M) * W) + 2 * ((#U : ℝ) * W) := by
        rw [sum_add_distrib, ← mul_sum, hD, sum_const, nsmul_eq_mul]
        ring
    _ = Y + 2 * ∏ g, ((#(P g) : ℝ) * (harmonicMass <| P g)⁻¹) ^ M := by
        rw [hE, ← prod_mul_distrib, ← prod_mul_distrib]
        simp only [← mul_pow, mul_inv_cancel₀ (hV _).ne', one_pow, prod_const_one, mul_one]

/-- **The physical norm on an interval.** If `‖f‖ ≤ B` on `[a, b)` with `b - a ≤ Y + 1`, then
`physicalNormSq P M [a, b) f ≤ B² (Y + 2 ∏_g (|P_g| V_g⁻¹)^M)`. -/
theorem physicalNormSq_Ico_le {f : ℕ → ℂ} {B : ℝ}
    (hf : ∀ n ∈ Ico a b, ‖f n‖ ≤ B) :
    physicalNormSq P M (Ico a b) f ≤
      B ^ 2 * (Y + 2 * ∏ g, ((#(P g) : ℝ) * (harmonicMass <| P g)⁻¹) ^ M) := by
  calc _
      ≤ ∑ n ∈ Ico a b, B ^ 2 * ((#(physicalLists P M n) : ℝ) *
          ∏ g, (harmonicMass <| P g)⁻¹ ^ M) := by
        refine sum_le_sum fun n hn => ?_
        rw [← mul_assoc]
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ <| Nat.cast_nonneg _) <| prod_nonneg fun g _ => pow_nonneg (inv_nonneg.2 (hV g).le) _
        bound
    _ ≤ _ := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left (sum_card_physicalLists_le hdisj hprime hV M hab hba)
          <| sq_nonneg _

end

/-- A set of primes in `[lo, hi]` has at most `hi` elements. -/
private theorem card_le_of_subset_primesIcc {S : Finset ℕ} {lo hi : ℝ} (hhi : 0 ≤ hi)
    (hS : S ⊆ primesIcc lo hi) : (#S : ℝ) ≤ hi := by
  have := card_le_card fun p hp => by
    obtain ⟨hp₁, hp₂⟩ := mem_filter.1 <| hS hp
    exact mem_Icc.2 ⟨hp₂.one_lt.le, mem_Icc.1 hp₁ |>.2⟩
  rw [Nat.card_Icc, Nat.add_sub_cancel] at this
  exact Nat.cast_le.2 this |>.trans <| Nat.floor_le hhi

/-- Eventually `2 ∏_g (|P_g| V_g⁻¹)^M ≤ √x` for groups as in (6.1): `|P_g| ≤ exp(L^{0.46})`,
`V_g ≥ v₋` and `s_P ≤ 2C₀T`, while `T L^{0.46} = o(L)`. -/
theorem eventually_two_mul_prod_card_le_sqrt (c₀ C₀ vlo vhi : ℝ) (hvlo : 0 < vlo) (M : ℕ) :
    ∀ᶠ x : ℝ in atTop,
      ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (P : ι → Finset ℕ) (big : Finset ι),
        GroupAdmissible c₀ C₀ vlo vhi x P big →
        2 * ∏ g, ((#(P g) : ℝ) * (harmonicMass (P g))⁻¹) ^ M ≤ √x := by
  set β := max 1 vlo⁻¹
  set C := max C₀ 0
  set K := M * (2 * C) * (1 + Real.log β)
  have hβ : 1 ≤ β := le_max_left _ _
  have hlogβ := Real.log_nonneg hβ
  have hK : 0 ≤ K := by positivity
  have hlog := isLittleO_log_rpow_atTop (show (0 : ℝ) < 0.04 by norm_num) |>.bound one_pos
  have hL := Real.tendsto_log_atTop
  filter_upwards [hL.eventually hlog, hL.eventually_ge_atTop 1,
    hL.eventually (tendsto_rpow_atTop (show (0 : ℝ) < 0.5 by norm_num) |>.eventually_ge_atTop
      (2 * (K + 1))), eventually_gt_atTop 0]
    with x hlogL hL1 hL5 hx0 ι _ _ P big hP
  set L := Real.log x
  set T := Real.log L
  have hT0 := Real.log_nonneg hL1
  have hL0 : 0 < L := by linarith
  have hT : T ≤ L ^ᵣ 0.04 := by
    rw [one_mul, Real.norm_of_nonneg hT0, Real.norm_of_nonneg (Real.rpow_nonneg hL0.le _)]
      at hlogL
    exact hlogL
  -- `s_P ≤ 2 C T`
  have hs : (Fintype.card ι : ℝ) ≤ 2 * C * T := by
    have h := card_sdiff_add_card_eq_card (subset_univ big)
    rw [card_univ] at h
    have h₁ := hP.2.2.1
    have h₂ := hP.2.2.2.2.1
    have h₃ : C₀ * T ≤ C * T := mul_le_mul_of_nonneg_right (le_max_left _ _) hT0
    rw [← h]
    push_cast
    linarith
  -- each factor is at most `E = exp(L^{0.46}) β`
  set E := Real.exp (L ^ᵣ 0.46) * β
  have hE1 : 1 ≤ E := one_le_mul_of_one_le_of_one_le
    (Real.one_le_exp (Real.rpow_nonneg hL0.le _)) hβ
  have hfac : ∀ g, (#(P g) : ℝ) * (harmonicMass (P g))⁻¹ ≤ E := by
    intro g
    have hV := hP.2.2.2.2.2.1 g |>.1
    have hcard : (#(P g) : ℝ) ≤ Real.exp (L ^ᵣ 0.46) := by
      by_cases hg : g ∈ big
      · exact card_le_of_subset_primesIcc (Real.exp_pos _).le (hP.2.2.2.2.2.2.2.1 g hg)
      · refine card_le_of_subset_primesIcc (Real.exp_pos _).le
          (hP.2.2.2.2.2.2.1 g hg) |>.trans (Real.exp_le_exp.2 ?_)
        exact Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
    exact mul_le_mul hcard (inv_anti₀ hvlo hV |>.trans (le_max_right _ _)) (inv_nonneg.2 (hvlo.trans_le hV).le) (Real.exp_pos _).le
  have hprod := calc _ ≤ E ^ ((M * Fintype.card ι : ℕ) : ℝ) :=
        le_of_le_of_eq (prod_le_prod₀ (fun g _ => pow_nonneg (mul_nonneg (Nat.cast_nonneg _)
            (inv_nonneg.2 (hvlo.trans_le (hP.2.2.2.2.2.1 g).1).le)) _)
            fun g _ => pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg _)
              (inv_nonneg.2 (hvlo.trans_le (hP.2.2.2.2.2.1 g).1).le)) (hfac g) _) (by
          rw [prod_const, card_univ, ← pow_mul, Real.rpow_natCast])
      _ ≤ E ^ ((M : ℝ) * (2 * C * T)) := by
          refine Real.rpow_le_rpow_of_exponent_le hE1 ?_
          push_cast
          gcongr
  -- `log 2 + log E · M · 2CT ≤ L / 2`
  have hlogE : Real.log E = L ^ᵣ 0.46 + Real.log β := by
    rw [Real.log_mul (Real.exp_pos _).ne' (by linarith), Real.log_exp]
  have h46 : 1 ≤ L ^ᵣ 0.46 := Real.one_le_rpow hL1 (by norm_num)
  have h50 : L ^ᵣ 0.46 * L ^ᵣ 0.04 = L ^ᵣ 0.5 := by
    rw [← Real.rpow_add hL0]
    norm_num
  have hhalf : L ^ᵣ 0.5 * L ^ᵣ 0.5 = L := by
    rw [← Real.rpow_add hL0]
    norm_num
  have hkey : Real.log 2 + Real.log E * ((M : ℝ) * (2 * C * T)) ≤ L / 2 := by
    have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
    have hC : 0 ≤ C := le_max_right _ _
    have h₂ : Real.log E * ((M : ℝ) * (2 * C * T)) ≤ K * L ^ᵣ 0.5 := by
      calc _
          ≤ (1 + Real.log β) * L ^ᵣ 0.46 * ((M : ℝ) * (2 * C) * L ^ᵣ 0.04) := by
            rw [show (M : ℝ) * (2 * C * T) = (M : ℝ) * (2 * C) * T by ring]
            refine mul_le_mul (by
              rw [hlogE]
              nlinarith) (mul_le_mul_of_nonneg_left hT (by positivity)) (by positivity)
              (by positivity)
        _ = K * (L ^ᵣ 0.46 * L ^ᵣ 0.04) := by ring
      rw [h50]
    have h₃ : 2 * (K + 1) * L ^ᵣ 0.5 ≤ L := le_of_le_of_eq (mul_le_mul_of_nonneg_right hL5 (by linarith))
        hhalf
    nlinarith
  calc _
      ≤ Real.exp (Real.log 2) * Real.exp (Real.log E * ((M : ℝ) * (2 * C * T))) := by
        rw [Real.exp_log (by norm_num), ← Real.rpow_def_of_pos (by linarith)]
        gcongr
    _ ≤ Real.exp (L / 2) := by
        rw [← Real.exp_add]
        exact Real.exp_le_exp.2 hkey
    _ = _ := by
        rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hx0]
        congr 1
        ring

end

/-!
# The absolute bound of a pattern pairing

The generic bound behind Lemma G2a of `blueprint/two_sided_correlation.md` §4.2: bounding every
factor of `patternPairing` absolutely, keeping each damping with its list sum.

* `sup_z z^M q₀^{z/2} < ∞`, so `#lists(n) q₀^{(ω(n) - Ms)₊/2} ≤ c^s` with `c = c(M, q₀)`.
* The auxiliary labels have mass exactly `1` (`sum_labelMass`, `Setup.lean`).
* Hence `‖patternPairing‖ ≤ |S| κ_K sup|g| (β^{2M} c²)^s` with `β = max 1 v₋⁻¹`.
-/

open Finset

/-- `z^M q₀^{z/2} ≤ c q₀^{M/2}` for all `z`, for some `c ≥ 1`. -/
theorem exists_pow_mul_sqrt_pow_le {q₀ : ℝ} (hq₀ : 0 < q₀) (hq₀₁ : q₀ < 1) (M : ℕ) :
    ∃ c : ℝ, 1 ≤ c ∧ ∀ z : ℕ, (z : ℝ) ^ M * Real.sqrt q₀ ^ z ≤ c * Real.sqrt q₀ ^ M := by
  have hs0 := Real.sqrt_pos.2 hq₀
  have hs1 := Real.sqrt_lt' one_pos |>.2 <| by rw [one_pow]; exact hq₀₁
  have ht := tendsto_pow_const_mul_const_pow_of_abs_lt_one M
    <| show |Real.sqrt q₀| < 1 by grind
  obtain ⟨K, hK⟩ := ht.bddAbove_range
  refine ⟨max 1 <| K / Real.sqrt q₀ ^ M, le_max_left _ _, fun z => ?_⟩
  exact le_trans (hK ⟨z, rfl⟩) <| le_of_eq_of_le (by field_simp) <| mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_pos hs0 M).le

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- **A list sum with its damping.** If `z^M q₀^{z/2} ≤ c q₀^{M/2}` for all `z`, then
`#lists(n) q₀^{(ω(n) - Ms)₊/2} ≤ c^s`: `#lists(n) ≤ ∏_g ω_g(n)^M`. -/
theorem card_physicalLists_mul_damping_le (P : ι → Finset ℕ) {q₀ : ℝ} (hq₀ : 0 < q₀)
    (hq₀₁ : q₀ < 1) {M : ℕ} {c : ℝ}
    (hc : ∀ z : ℕ, (z : ℝ) ^ M * Real.sqrt q₀ ^ z ≤ c * Real.sqrt q₀ ^ M) (n : ℕ) :
    (#(physicalLists P M n) : ℝ) *
        Real.sqrt q₀ ^ (groupPrimeCount P n - M * Fintype.card ι) ≤
      c ^ Fintype.card ι := by
  set r := Real.sqrt q₀
  have hr0 : 0 < r := Real.sqrt_pos.2 hq₀
  have hr1 : r ≤ 1 := Real.sqrt_lt' one_pos |>.2 (by rw [one_pow]; exact hq₀₁) |>.le
  have hpos : 0 < ∏ _g : ι, r ^ M := prod_pos fun _ _ => pow_pos hr0 M
  -- `q₀^{(ω - Ms)₊/2} q₀^{Ms/2} ≤ q₀^{ω/2} = ∏_g q₀^{ω_g/2}`
  have hdamp : r ^ (groupPrimeCount P n - M * Fintype.card ι) * ∏ _g : ι, r ^ M ≤
      ∏ g, r ^ primeCount (P g) n := by
    rw [prod_const, card_univ, ← pow_mul, ← pow_add, prod_pow_eq_pow_sum]
    exact pow_le_pow_of_le_one hr0.le hr1 <| by unfold groupPrimeCount; omega
  have hcard : (#(physicalLists P M n) : ℝ) ≤ ∏ g, (primeCount (P g) n : ℝ) ^ M := by
    exact_mod_cast card_physicalLists_le P M n
  have h₁ : (#(physicalLists P M n) : ℝ) *
      r ^ (groupPrimeCount P n - M * Fintype.card ι) * ∏ _g : ι, r ^ M ≤
      c ^ Fintype.card ι * ∏ _g : ι, r ^ M := by
    calc (#(physicalLists P M n) : ℝ) *
          r ^ (groupPrimeCount P n - M * Fintype.card ι) * ∏ _g : ι, r ^ M
        ≤ (∏ g, (primeCount (P g) n : ℝ) ^ M) * ∏ g, r ^ primeCount (P g) n := by
          rw [mul_assoc]
          exact mul_le_mul hcard hdamp (by positivity)
            <| prod_nonneg fun _ _ => by positivity
      _ = ∏ g, (primeCount (P g) n : ℝ) ^ M * r ^ primeCount (P g) n :=
          prod_mul_distrib.symm
      _ ≤ ∏ _g : ι, c * r ^ M :=
          prod_le_prod₀ (fun _ _ => by positivity) fun g _ => hc _
      _ = c ^ Fintype.card ι * ∏ _g : ι, r ^ M := by
          rw [prod_mul_distrib, prod_const, card_univ]
  exact le_of_mul_le_mul_right h₁ hpos

/-- `‖D^{iζ}‖ ≤ 1` for a natural number `D`. -/
theorem norm_natCast_cpow_mul_I_le (D : ℕ) (ζ : ℝ) :
    ‖(D : ℂ) ^ ((ζ : ℂ) * Complex.I)‖ ≤ 1 := by
  rcases Nat.eq_zero_or_pos D with hD | hD
  · subst hD
    by_cases hζ : (ζ : ℂ) * Complex.I = 0
    · rw [hζ, Complex.cpow_zero, norm_one]
    · simp [*]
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
  have hVpos : ∀ h, 0 < harmonicMass (P h) := fun h => hvlo.trans_le <| hV h
  have hκ : 0 ≤ κK := (norm_nonneg _).trans <| hK 0 0 0
  have hLg : 0 ≤ Lg := (norm_nonneg _).trans <| hg 0
  have hc0 : 0 ≤ c := by linarith
  have hβ : 1 ≤ β := le_max_left _ _
  have hBnn : 0 ≤ B := pow_nonneg (pow_nonneg (by linarith) _) _
  have hΛ : ∀ n, 0 ≤ Λ n := fun n => pow_nonneg (Real.sqrt_nonneg _) _
  have haux : ∀ a, 0 ≤ aux a := fun a => prod_nonneg fun h _ => prod_nonneg fun i _ =>
    inv_nonneg.2 <| mul_nonneg (hVpos h).le <| Nat.cast_nonneg _
  have hlist : ∀ n, (#(physicalLists P (J + 1) n) : ℝ) * Λ n ≤ c ^ s := fun n =>
    card_physicalLists_mul_damping_le P hq₀ hq₀₁ hc n
  -- the mass of one edge
  have hmass : ∀ a, 0 ≤ ∏ h, (harmonicMass <| P h)⁻¹ ^ (J + 1) *
      (∏ i ∈ C h, (harmonicMass (P h) * a h i)⁻¹) * (harmonicMass <| P h)⁻¹ ^ ((C h).card + 1) ∧
      ∏ h, (harmonicMass <| P h)⁻¹ ^ (J + 1) *
      (∏ i ∈ C h, (harmonicMass (P h) * a h i)⁻¹) * (harmonicMass <| P h)⁻¹ ^ ((C h).card + 1) ≤
      B * aux a := by
    intro a
    have hinv : ∀ h, 0 ≤ (harmonicMass <| P h)⁻¹ := fun h => inv_nonneg.2 (hVpos h).le
    have hβh : ∀ h, (harmonicMass <| P h)⁻¹ ≤ β := fun h =>
      (inv_anti₀ hvlo (hV h)).trans <| le_max_right _ _
    have heq : ∏ h, (harmonicMass <| P h)⁻¹ ^ (J + 1) *
        (∏ i ∈ C h, (harmonicMass (P h) * a h i)⁻¹) * (harmonicMass <| P h)⁻¹ ^ ((C h).card + 1) =
        (∏ h, (harmonicMass <| P h)⁻¹ ^ (J + 1) * (harmonicMass <| P h)⁻¹ ^ ((C h).card + 1)) *
          aux a := by
      rw [← prod_mul_distrib]
      exact prod_congr rfl fun h _ => by ring
    rw [heq]
    have hβ0 : 0 ≤ β := by linarith
    refine ⟨mul_nonneg (prod_nonneg fun h _ =>
        mul_nonneg (pow_nonneg (hinv h) _) <| pow_nonneg (hinv h) _) <| haux a,
      mul_le_mul_of_nonneg_right ?_ <| haux a⟩
    rw [hB, show (β ^ (2 * (J + 1))) ^ s = ∏ _h : ι, β ^ (2 * (J + 1)) by
      rw [prod_const, card_univ]]
    refine prod_le_prod₀ (fun h _ => mul_nonneg (pow_nonneg (hinv h) _)
      <| pow_nonneg (hinv h) _) fun h _ => ?_
    have hCh : (C h).card + 1 ≤ J + 1 := by
      have := card_le_univ <| C h
      rw [Fintype.card_fin] at this
      omega
    calc (harmonicMass <| P h)⁻¹ ^ (J + 1) * (harmonicMass <| P h)⁻¹ ^ ((C h).card + 1)
        ≤ β ^ (J + 1) * β ^ (J + 1) := mul_le_mul (pow_le_pow_left₀ (hinv h) (hβh h) _)
          ((pow_le_pow_left₀ (hinv h) (hβh h) _).trans <| pow_le_pow_right₀ hβ hCh)
          (pow_nonneg (hinv h) _) <| pow_nonneg hβ0 _
      _ = β ^ (2 * (J + 1)) := by ring
  -- one term
  have hterm : ∀ n p a p', ‖((∏ h, (harmonicMass <| P h)⁻¹ ^ (J + 1) *
          (∏ i ∈ C h, (harmonicMass (P h) * a h i)⁻¹) *
          (harmonicMass <| P h)⁻¹ ^ ((C h).card + 1) : ℝ) : ℂ) *
        starRingEnd ℂ (f n) * K p p' a *
        ((edgeProduct C p a : ℂ) ^ ((ζ : ℂ) * Complex.I)) *
        ((Λ n * Λ (n + edgeProduct C p a) : ℝ) : ℂ) * g (n + edgeProduct C p a)‖ ≤
      B * aux a * κK * Lg * (Λ n * Λ (n + edgeProduct C p a)) := by
    intro n p a p'
    obtain ⟨hm0, hm⟩ := hmass a
    rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Complex.norm_conj, Real.norm_of_nonneg hm0, Real.norm_of_nonneg <| mul_nonneg (hΛ n) <| hΛ _]
    have h₁ := norm_natCast_cpow_mul_I_le (edgeProduct C p a) ζ
    have hBw : 0 ≤ B * aux a := mul_nonneg hBnn <| haux a
    have hΛ2 := mul_nonneg (hΛ n) <| hΛ <| n + edgeProduct C p a
    calc _ ≤ B * aux a * 1 * κK * 1 * (Λ n * Λ (n + edgeProduct C p a)) * Lg :=
          mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul
            (mul_le_mul hm (hf n) (norm_nonneg _) hBw) (hK p p' a) (norm_nonneg _)
            <| by rw [mul_one]; exact hBw) h₁ (norm_nonneg _)
            <| by rw [mul_one]; exact mul_nonneg hBw hκ) hΛ2) (hg _) (norm_nonneg _)
            <| by rw [mul_one, mul_one]; exact mul_nonneg (mul_nonneg hBw hκ) hΛ2
      _ = B * aux a * κK * Lg * (Λ n * Λ (n + edgeProduct C p a)) := by ring
  -- the target lists, by all physical lists at `n + D`
  have hinner : ∀ n p a (T : Finset (ι → Fin (J + 1) → ℕ)),
      T ⊆ physicalLists P (J + 1) (n + edgeProduct C p a) →
      ∑ _p' ∈ T, B * aux a * κK * Lg * (Λ n * Λ (n + edgeProduct C p a)) ≤
        κK * Lg * B * c ^ s * Λ n * aux a := by
    intro n p a T hT
    rw [sum_const, nsmul_eq_mul]
    have hcard : (#T : ℝ) ≤ #(physicalLists P (J + 1) <| n + edgeProduct C p a) := by
      exact_mod_cast card_le_card hT
    have hl := hlist <| n + edgeProduct C p a
    have h0 : 0 ≤ B * aux a * κK * Lg * Λ n :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hBnn <| haux a) hκ) hLg) <| hΛ n
    have hΛ' := hΛ <| n + edgeProduct C p a
    calc (#T : ℝ) * (B * aux a * κK * Lg * (Λ n * Λ (n + edgeProduct C p a)))
        = (#T : ℝ) * Λ (n + edgeProduct C p a) * (B * aux a * κK * Lg * Λ n) := by ring
      _ ≤ (#(physicalLists P (J + 1) <| n + edgeProduct C p a) : ℝ) * Λ (n + edgeProduct C p a) *
          (B * aux a * κK * Lg * Λ n) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcard hΛ') h0
      _ ≤ c ^ s * (B * aux a * κK * Lg * Λ n) :=
          mul_le_mul_of_nonneg_right hl h0
      _ = κK * Lg * B * c ^ s * Λ n * aux a := by ring
  have hB0 : 0 ≤ κK * Lg * B * c ^ s :=
    mul_nonneg (mul_nonneg (mul_nonneg hκ hLg) hBnn) <| pow_nonneg hc0 _
  unfold patternPairing
  refine (norm_sum_le _ _).trans ?_
  refine (sum_le_sum fun n _ => (norm_sum_le _ _).trans <| sum_le_sum fun p _ =>
    (norm_sum_le _ _).trans <| sum_le_sum fun a _ => (norm_sum_le _ _).trans
      <| sum_le_sum fun p' _ => hterm n p a p').trans ?_
  refine (sum_le_sum fun n _ => sum_le_sum fun p _ => sum_le_sum fun a _ =>
    hinner n p a _ <| filter_subset _ _).trans ?_
  have haux1 : ∑ a ∈ auxLabels P C, aux a = 1 := sum_labelMass (fun h => (hVpos h).ne') C
  simp_rw [← mul_sum, haux1]
  simp only [sum_const, nsmul_eq_mul, mul_one]
  calc _
      ≤ ∑ _n ∈ S, c ^ s * (κK * Lg * B * c ^ s) := by
        refine sum_le_sum fun n _ => ?_
        calc _
            = (#(physicalLists P (J + 1) n) : ℝ) * Λ n * (κK * Lg * B * c ^ s) := by ring
          _ ≤ c ^ s * (κK * Lg * B * c ^ s) :=
              mul_le_mul_of_nonneg_right (hlist n) hB0
    _ = #S * κK * Lg * (β ^ (2 * (J + 1)) * c ^ 2) ^ s := by
        rw [sum_const, nsmul_eq_mul, hB, mul_pow, ← pow_mul, ← pow_mul]
        ring

end Erdos408.TwoSided.GraphBounds
