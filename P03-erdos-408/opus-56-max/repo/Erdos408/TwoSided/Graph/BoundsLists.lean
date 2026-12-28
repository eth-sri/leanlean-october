module

public import Erdos408.TwoSided.Setup
public import Mathlib.Data.Int.CardIntervalMod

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

open Filter Finset

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The product `Π(p) = ∏_g ∏_i p_{g,i}` of the labels of a list. -/
def listProduct {M } (p : ι → Fin M → ℕ)  :=
  ∏ g, ∏ i, p g i

section
variable {P : ι → Finset ℕ} (hdisj : ∀ g h, g ≠ h → Disjoint (P g) (P h)) (hprime : ∀ g, ∀ p ∈ P g, p.Prime)
include hdisj hprime

/-- The labels of a physical list are distinct primes dividing `n`, so `Π(p) ∣ n`. -/
theorem listProduct_dvd {M n } {p }
    (hp : p ∈ physicalLists P M n) : listProduct p ∣ n := by
  obtain ⟨hmem, hlist⟩ := mem_filter.1 hp
  have hmem' : ∀ g i, p g i ∈ P g := by grind
  set e : ι × Fin M → ℕ := fun gi => p gi.1 gi.2
  rw [show listProduct p = ∏ y ∈ univ.image e, y by
      rw [prod_image (by
          rintro ⟨g, i⟩ - ⟨h, j⟩ - hgh
          simp only [e] at hgh
          by_cases hg : g = h
          · grind
          · exact absurd (hmem' h j) (Finset.disjoint_left.1 (hdisj g h hg) (hgh ▸ hmem' g i))), listProduct, ← Fintype.prod_prod_type']]
  refine Finset.prod_primes_dvd n (fun y hy => ?_) fun y hy => ?_
  · obtain ⟨⟨g, i⟩, -, rfl⟩ := mem_image.1 hy
    exact (hprime g _ (hmem' g i)).prime
  grind

/-- **The physical norm on an interval.** If `‖f‖ ≤ B` on `[a, b)` with `b - a ≤ Y + 1`, then
`physicalNormSq P M [a, b) f ≤ B² (Y + 2 ∏_g (|P_g| V_g⁻¹)^M)`. -/
theorem physicalNormSq_Ico_le (hV : ∀ g, 0 < harmonicMass (P g)) (M) {a b : ℕ}
    (hab : a ≤ b) {Y } (hba : (b : ℝ) - a ≤ Y + 1) {f } {B : ℝ}
    (hf : ∀ n ∈ Ico a b, ‖f n‖ ≤ B) :
    physicalNormSq P M (Ico a b) f ≤
      B ^ 2 * (Y + 2 * ∏ g, ((#(P g) : ℝ) * (harmonicMass (P g))⁻¹) ^ M) := by
  have hW : 0 ≤ ∏ g, (harmonicMass (P g))⁻¹ ^ M :=
    prod_nonneg fun g _ => pow_nonneg (inv_nonneg.2 (hV g).le) _
  calc _
      ≤ ∑ n ∈ Ico a b, B ^ 2 * (#(physicalLists P M n) *
          ∏ g, (harmonicMass (P g))⁻¹ ^ M) := by
        refine sum_le_sum fun n hn => ?_
        rw [← mul_assoc]
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)) hW
        exact pow_le_pow_left₀ (norm_nonneg _) (hf n hn) 2
    _ ≤ _ := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left (by
            set U := Fintype.piFinset fun g => Fintype.piFinset fun _ : Fin M => P g
            set W := ∏ g, (harmonicMass (P g))⁻¹ ^ M
            have hW : 0 ≤ W := prod_nonneg fun g _ => pow_nonneg (inv_nonneg.2 (hV g).le) _
            have hmemU : ∀ p ∈ U, ∀ g i, p g i ∈ P g := by grind
            have hpos : ∀ p ∈ U, 0 < listProduct p := fun p hp =>
              prod_pos fun g _ => prod_pos fun i _ => (hprime g _ (hmemU p hp g i)).pos
            have hE : (#U : ℝ) = ∏ g, (#(P g) : ℝ) ^ M := by
              simp [U, Fintype.card_piFinset]
            calc _
                ≤ ∑ n ∈ Ico a b, (#{p ∈ U | listProduct p ∣ n} : ℝ) * W :=
                  sum_le_sum fun n _ => mul_le_mul_of_nonneg_right (by exact_mod_cast (fun n =>
                        card_le_card fun p hp => mem_filter.2 ⟨(mem_filter.1 hp).1, listProduct_dvd hdisj hprime hp⟩) n) hW
              _ = _ := by rw [← sum_mul, show ∑ n ∈ Ico a b, (#{p ∈ U | listProduct p ∣ n} : ℝ) = ∑ p ∈ U, (#{n ∈ Ico a b | listProduct p ∣ n} : ℝ) by
                  simp only [card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
                  exact sum_comm]
              _ ≤ _ :=
                  mul_le_mul_of_nonneg_right (sum_le_sum (show ∀ p ∈ U, (#{n ∈ Ico a b | listProduct p ∣ n} : ℝ) ≤ Y * ∏ g, ∏ i, (p g i : ℝ) ⁻¹ + 2 by
                      intro p hp
                      have hprod : (1 : ℝ) ≤ listProduct p := by exact_mod_cast hpos p hp
                      have h := by
                          have hd := (hpos p hp)
                          have h := Nat.Ico_filter_modEq_card a b hd 0
                          rw [← show {n ∈ Ico a b | Erdos408.TwoSided.GraphBounds.listProduct p ∣ n} = {n ∈ Ico a b | n ≡ 0 [MOD Erdos408.TwoSided.GraphBounds.listProduct p]} from filter_congr fun n _ => Nat.modEq_zero_iff_dvd.symm] at h
                          have := (Rat.cast_le (K := ℝ)).2 (show #{n ∈ Ico a b | Erdos408.TwoSided.GraphBounds.listProduct p ∣ n} ≤ ((b : ℚ) - a) / Erdos408.TwoSided.GraphBounds.listProduct p + 1 by exact_mod_cast (show ((#{n ∈ Ico a b | Erdos408.TwoSided.GraphBounds.listProduct p ∣ n} : ℤ) : ℚ) ≤ ((b : ℚ) - a) / Erdos408.TwoSided.GraphBounds.listProduct p + 1 by
                              rw [h]
                              push_cast
                              refine max_le ?_ ?_
                              · have h₁ := Int.ceil_lt_add_one ((b : ℚ) / Erdos408.TwoSided.GraphBounds.listProduct p)
                                have h₂ := Int.le_ceil ((a : ℚ) / Erdos408.TwoSided.GraphBounds.listProduct p)
                                simp only [sub_zero]
                                rw [sub_div]
                                linarith
                              · have : (0 : ℚ) ≤ ((b : ℚ) - a) / Erdos408.TwoSided.GraphBounds.listProduct p :=
                                  div_nonneg (sub_nonneg.2 (by exact_mod_cast hab)) (show (0 : ℚ) < Erdos408.TwoSided.GraphBounds.listProduct p by exact_mod_cast hd).le
                                linarith))
                          push_cast at this
                          exact this
                      rw [show ∏ g, ∏ i, (p g i : ℝ) ⁻¹ = (listProduct p : ℝ)⁻¹ by simp only [listProduct, Nat.cast_prod, prod_inv_distrib]]
                      have h₁ : (b - a) / listProduct p ≤ (Y + 1) / listProduct p :=
                        by gcongr
                      have h₂ : (1 : ℝ) / listProduct p ≤ 1 := by rwa [div_le_one (by linarith)]
                      grind)) hW
              _ = Y * ((∏ g, harmonicMass (P g) ^ M) * W) + 2 * ((#U : ℝ) * W) := by
                  rw [sum_add_distrib, ← mul_sum, show ∑ p ∈ U, ∏ g, ∏ i, (p g i : ℝ) ⁻¹ = ∏ g, harmonicMass (P g) ^ M by
                      refine (prod_univ_sum (fun g => Fintype.piFinset fun _ : Fin M => P g)
                        (fun g pg => ∏ i, (pg i : ℝ) ⁻¹)).symm.trans
                        (prod_congr rfl fun g _ => ?_)
                      rw [← prod_univ_sum (fun _ : Fin M => P g) (fun _ p => (p : ℝ) ⁻¹), prod_const,
                        card_univ, Fintype.card_fin, harmonicMass]
                      simp, sum_const, nsmul_eq_mul]
                  ring
              _ = _ := by
                  rw [hE, ← prod_mul_distrib, ← prod_mul_distrib]
                  simp only [← mul_pow, mul_inv_cancel₀ (hV _).ne', one_pow, prod_const_one, mul_one])
          (sq_nonneg _)

end

/-- A set of primes in `[lo, hi]` has at most `hi` elements. -/
private theorem card_le_of_subset_primesIcc {S } {lo hi } (hhi : 0 ≤ hi)
    (hS : S ⊆ primesIcc lo hi) : #S ≤ hi := by
  have := card_le_card (fun p hp => by
        obtain ⟨hp₁, hp₂⟩ := mem_filter.1 (hS hp)
        exact mem_Icc.2 ⟨hp₂.one_lt.le, (mem_Icc.1 hp₁).2⟩)
  rw [Nat.card_Icc, Nat.add_sub_cancel] at this
  exact (Nat.cast_le.2 this).trans (Nat.floor_le hhi)

/-- Eventually `2 ∏_g (|P_g| V_g⁻¹)^M ≤ √x` for groups as in (6.1): `|P_g| ≤ exp(L^{0.46})`,
`V_g ≥ v₋` and `s_P ≤ 2C₀T`, while `T L^{0.46} = o(L)`. -/
theorem eventually_two_mul_prod_card_le_sqrt (c₀ C₀ vlo vhi) (hvlo : 0 < vlo) (M) :
    ∀ᶠ x : ℝ in atTop,
      ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (P : ι → Finset ℕ) (big : Finset ι),
        GroupAdmissible c₀ C₀ vlo vhi x P big →
        2 * ∏ g, (#(P g) * (harmonicMass (P g))⁻¹) ^ M ≤ √x := by
  set β := max 1 vlo⁻¹
  set C := max C₀ 0
  set K := M * (2 * C) * (1 + Real.log β)
  have hβ : 1 ≤ β := le_max_left _ _
  have hlogβ : 0 ≤ Real.log β := Real.log_nonneg hβ
  have hK : 0 ≤ K := by positivity
  have hL := Real.tendsto_log_atTop
  filter_upwards [hL.eventually ((isLittleO_log_rpow_atTop (show 0 < 0.04 by norm_num)).bound one_pos), hL.eventually_ge_atTop 1,
    hL.eventually ((tendsto_rpow_atTop (show 0 < 0.5 by norm_num)).eventually_ge_atTop
      (2 * (K + 1))), eventually_gt_atTop 0]
    with x hlogL hL1 hL5 hx0 ι _ _ P big hP
  set L := Real.log x
  set T := Real.log L
  have hT0 := Real.log_nonneg hL1
  have hL0 : 0 < L := by linarith
  have hs : Fintype.card ι ≤ 2 * C * T := by
    have h := card_sdiff_add_card_eq_card (subset_univ big)
    rw [card_univ] at h
    have h₁ := hP.2.2.1
    have h₂ := hP.2.2.2.2.1
    have h₃ : C₀ * T ≤ C * T := mul_le_mul_of_nonneg_right (le_max_left _ _) hT0
    rw [← h]
    push_cast
    linarith
  -- each factor is at most `E = exp(L^{0.46}) β`
  set E := Real.exp (L ^ (0.46 : ℝ)) * β
  have hE1 : 1 ≤ E := one_le_mul_of_one_le_of_one_le
    (Real.one_le_exp (Real.rpow_nonneg hL0.le _)) hβ
  have hprod : ∏ g, (#(P g) * (harmonicMass (P g))⁻¹) ^ M ≤
      E ^ ((M : ℝ) * (2 * C * T)) := by
    calc _ ≤ _ :=
          prod_le_prod₀ (fun g _ => pow_nonneg (mul_nonneg (Nat.cast_nonneg _)
            (inv_nonneg.2 (hvlo.trans_le (hP.2.2.2.2.2.1 g).1).le)) _)
            fun g _ => pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg _)
              (inv_nonneg.2 (hvlo.trans_le (hP.2.2.2.2.2.1 g).1).le)) ((show ∀ g, (#(P g) : ℝ) * (harmonicMass (P g))⁻¹ ≤ E by
                  intro g
                  have hV := (hP.2.2.2.2.2.1 g).1
                  exact mul_le_mul (by
                      by_cases hg : g ∈ big
                      · exact card_le_of_subset_primesIcc (Real.exp_pos _).le (hP.2.2.2.2.2.2.2.1 g hg)
                      · refine (card_le_of_subset_primesIcc (Real.exp_pos _).le
                          (hP.2.2.2.2.2.2.1 g hg)).trans (Real.exp_le_exp.2 ?_)
                        exact Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)) ((inv_anti₀ hvlo hV).trans (le_max_right _ _)) (inv_nonneg.2 (hvlo.trans_le hV).le) (Real.exp_pos _).le) g) _
      _ = E ^ ((M * Fintype.card ι : ℕ) : ℝ) := by
          rw [prod_const, card_univ, ← pow_mul, Real.rpow_natCast]
      _ ≤ E ^ ((M : ℝ) * (2 * C * T)) := by
          refine Real.rpow_le_rpow_of_exponent_le hE1 ?_
          push_cast
          gcongr
  -- `log 2 + log E · M · 2CT ≤ L / 2`
  have h46 : 1 ≤ L ^ (0.46 : ℝ) := Real.one_le_rpow hL1 (by norm_num)
  have h50 : L ^ (0.46 : ℝ) * L ^ (0.04 : ℝ) = L ^ (0.5 : ℝ) := by
    rw [← Real.rpow_add hL0]
    norm_num
  have h5 : 1 ≤ L ^ (0.5 : ℝ) := by grind
  calc 2 * ∏ g, ((#(P g) : ℝ) * (harmonicMass (P g))⁻¹) ^ M
      ≤ Real.exp (Real.log 2) * Real.exp (Real.log E * ((M : ℝ) * (2 * C * T))) := by
        rw [Real.exp_log (by norm_num), ← Real.rpow_def_of_pos (by linarith)]
        gcongr
    _ ≤ Real.exp (L / 2) := by
        rw [← Real.exp_add]
        exact Real.exp_le_exp.2 (by
            have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
            have h₂ : Real.log E * ((M : ℝ) * (2 * C * T)) ≤ K * L ^ (0.5 : ℝ) := by
              calc Real.log E * ((M : ℝ) * (2 * C * T))
                  ≤ (1 + Real.log β) * L ^ (0.46 : ℝ) * ((M : ℝ) * (2 * C) * L ^ (0.04 : ℝ)) := by
                    rw [show (M : ℝ) * (2 * C * T) = (M : ℝ) * (2 * C) * T by ring]
                    refine mul_le_mul (by
                        rw [show Real.log E = L ^ (0.46 : ℝ) + Real.log β by rw [Real.log_mul (Real.exp_pos _).ne' (by linarith), Real.log_exp]]
                        nlinarith) (mul_le_mul_of_nonneg_left (by
                        rwa [one_mul, Real.norm_of_nonneg hT0, Real.norm_of_nonneg (Real.rpow_nonneg hL0.le _)]
                          at hlogL) (by positivity)) (by positivity)
                      (by positivity)
                _ = K * (L ^ (0.46 : ℝ) * L ^ (0.04 : ℝ)) := by ring
                _ = K * L ^ (0.5 : ℝ) := by grind
            have h₃ : 2 * (K + 1) * L ^ (0.5 : ℝ) ≤ L := by
              calc 2 * (K + 1) * L ^ (0.5 : ℝ) ≤ L ^ (0.5 : ℝ) * L ^ (0.5 : ℝ) :=
                    mul_le_mul_of_nonneg_right hL5 (by linarith)
                _ = L := by
                    rw [← Real.rpow_add hL0]
                    norm_num
            nlinarith)
    _ = √x := by
        rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hx0]
        congr 1
        ring
