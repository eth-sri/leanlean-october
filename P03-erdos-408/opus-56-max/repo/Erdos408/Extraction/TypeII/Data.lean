module

public import Erdos408.Extraction.TypeII.Telescope

/-!
# The endpoint bounds at one scale

The explicit size `𝒩 = (2/(1-q))^{K N'} S_B` of the remainders, with
`S_B = (2T²⁰/c + 1)³ + (T + E₂ + 1)³` bounding `|f_𝔟 - C_𝔟|` on `[1, x²]`, and the bound
`|P (f_𝔟 - C_𝔟)| ≤ 2^{K N'} (2/(1-q))^K 𝒩` on `[1, x²]`.
-/

@[expose] public section

namespace Erdos408.TypeII

open Finset

/-- The bound `S_B` for the centred slot statistic on `[1, x²]`. -/
noncomputable def slotBound (c E₂ x)  :=
  (2 * logLog x ^ 20 / c + 1) ^ 3 + (logLog x + E₂ + 1) ^ 3

section
variable (q : ℝ) (K : ℕ) (CN c E₂ x : ℝ)

/-- The bound `𝒩` for the remainders. -/
noncomputable def normBound  :=
  (2 / (1 - q)) ^ (K * inertPerCluster K CN x) * slotBound c E₂ x

/-- The bound for the endpoint `P (f_𝔟 - C_𝔟)`. -/
noncomputable def endBound  :=
  2 ^ (K * inertPerCluster K CN x) * (2 / (1 - q)) ^ K * normBound q K CN c E₂ x

end

theorem slotBound_pos {c E₂ x } (hc : 0 < c) (hE₂ : 0 ≤ E₂) (hT : 0 ≤ logLog x) :
    1 ≤ slotBound c E₂ x := by
  unfold slotBound
  have h1 : 1 ≤ (2 * logLog x ^ 20 / c + 1) ^ 3 := one_le_pow₀ (by
    have : 0 ≤ 2 * logLog x ^ 20 / c := by positivity
    linarith)
  have h2 : 0 ≤ (logLog x + E₂ + 1) ^ 3 := by positivity
  linarith

variable {q cw : ℝ}

/-- The endpoint data at `x`. -/
theorem endpointData_of (hq : 0 < q) (hq₁ : q < 1) (hcw : 0 ≤ cw) (hcw₁ : cw ≤ 1)
    {K : ℕ} (hK : 1 ≤ K) {CN c E₂ x : ℝ} (hc : 0 < c) (hx : 2 ≤ x) (hL : 1 < Real.log x)
    (hT : 0 < logLog x)
    (hlay : 2 * (inertPerCluster K CN x + 1) * K ≤ 4 / 100 * logLog x)
    (hV : ∀ a, 1 / 10 ≤ a → 1 / 2 ≤ harmonicMass (band x a))
    (hsmall : Real.exp (2 * Real.log x ^ (19 / 100 : ℝ)) ≤ x ^ (c / logLog x ^ 20))
    (hE₂ : ∀ y, 2 ≤ y → ∑ p ∈ primesIoc 1 y, (1 : ℝ) / p ≤ logLog y + E₂) (hE₂0 : 0 ≤ E₂)
    {k : ℕ} (hk : k ≤ 2) {u v } {B : (Fin k → ℕ) → ℝ}
    (hadm : AdmissibleSlots c x u v) (hB : ∀ Q, 0 ≤ B Q ∧ B Q ≤ 1) :
    EndpointData q cw K CN x u v B (normBound q K CN c E₂ x) where
  one_le_K := hK
  q_pos := hq
  log_gt := hL
  logLog_pos := hT
  layout := hlay
  small a ha p hp i := by
    have hL0 : 0 < Real.log x := by linarith
    have h1 : Real.log x ^ a ≤ Real.log x ^ (19 / 100 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hL.le ha
    refine (show (p : ℝ) ≤ Real.exp (2 * Real.log x ^ a) by exact (Nat.le_floor_iff (by positivity)).1 (mem_Icc.1 (mem_filter.1 hp).1).2).trans ?_
    calc Real.exp (2 * Real.log x ^ a) ≤ Real.exp (2 * Real.log x ^ (19 / 100 : ℝ)) :=
          Real.exp_le_exp.2 (by linarith)
      _ ≤ x ^ (c / logLog x ^ 20) := hsmall
      _ ≤ x ^ u i := Real.rpow_le_rpow_of_exponent_le (by linarith) (hadm.1 i)
  norm_pos := by
    unfold normBound
    have h1 := slotBound_pos (E₂ := E₂) (x := x) hc hE₂0 hT.le
    positivity
  rest_le S hS h h1 hh := by
    have hV' : ∀ (c : Fin K) i, i < inertPerCluster K CN x →
        1 / 2 ≤ harmonicMass (band x (inertExponent K x c i)) := fun c' i hi =>
      hV _ (by linarith [(inertExponent_mem hK hT hlay c'.isLt hi).1])
    refine (show |monoRest q cw K x u v B S h| ≤ (2 / (1 - q)) ^ (K * Erdos408.inertPerCluster K CN x) * |slotCount x u v B h - slotMean x u v B| by
        have hrest0 : 0 ≤ ∏ c, ∏ i ∈ (S c).erase (distIndex S c),
            bandWeight q x (inertExponent K x c i) h :=
          prod_nonneg fun c _ => prod_nonneg fun i _ => bandWeight_nonneg hq _ _ _
        unfold monoRest
        rw [abs_mul, abs_mul, abs_of_nonneg hrest0]
        have h1 := mul_le_mul (show |monoCoeff cw S| ≤ 1 by
            unfold monoCoeff
            rw [abs_prod]
            refine prod_le_one₀ (fun _ _ => abs_nonneg _) fun c _ => ?_
            rw [abs_neg, abs_pow, abs_neg, abs_of_nonneg hcw]
            exact pow_le_one₀ hcw hcw₁) (show ∏ c, ∏ i ∈ (S c).erase (distIndex S c), bandWeight q x (inertExponent K x c i) h ≤ (2 / (1 - q)) ^ (K * Erdos408.inertPerCluster K CN x) by
                rw [show (2 / (1 - q)) ^ (K * Erdos408.inertPerCluster K CN x) = ∏ _c : Fin K, (2 / (1 - q)) ^ Erdos408.inertPerCluster K CN x by
                  rw [prod_const, card_univ, Fintype.card_fin, ← pow_mul, mul_comm]]
                refine prod_le_prod₀ (fun c _ => prod_nonneg fun i _ => bandWeight_nonneg hq _ _ _)
                  fun c _ => ?_
                have hsub := ((mem_clusterSets.1 hS) c).2
                calc _
                    ≤ _ :=
                      prod_le_prod₀ (fun i _ => bandWeight_nonneg hq _ _ _) fun i hi =>
                        ((show ∀ (c : Fin K) i, i < Erdos408.inertPerCluster K CN x → 0 ≤ bandWeight q x (inertExponent K x c i) h ∧ bandWeight q x (inertExponent K x c i) h ≤ 2 / (1 - q) by
                            intro c i hi
                            refine ⟨bandWeight_nonneg hq _ _ _,
                              (bandWeight_le hq hq₁ _ _ _ (by linarith [hV' c i hi])).trans ?_⟩
                            rw [div_le_div_iff₀ (by nlinarith [hV' c i hi]) (by linarith)]
                            nlinarith [hV' c i hi]) c i (mem_range.1 (hsub (mem_of_mem_erase hi)))).2
                  _ = _ := prod_const _
                  _ ≤ _ := by
                      refine pow_le_pow_right₀ (by
                          rw [le_div_iff₀ (by linarith)]
                          linarith) ?_
                      calc _ ≤ _ := card_erase_le
                        _ ≤ _ := card_le_card hsub
                        _ = Erdos408.inertPerCluster K CN x := card_range (Erdos408.inertPerCluster K CN x)) hrest0 zero_le_one
        rw [one_mul] at h1
        exact mul_le_mul_of_nonneg_right h1 (abs_nonneg _)).trans ?_
    unfold normBound
    have h2 : 0 < 1 - q := by linarith
    have h3 : 0 ≤ (2 / (1 - q)) ^ (K * inertPerCluster K CN x) := by positivity
    exact mul_le_mul_of_nonneg_left (by
        have hf0 := show 0 ≤ slotCount x u v B h from sum_nonneg fun _ _ => (fun Q => (hB Q).1) _
        have hC0 := show 0 ≤ slotMean x u v B from sum_nonneg fun _ _ => div_nonneg ((fun Q => (hB Q).1) _) (prod_nonneg fun _ _ => Nat.cast_nonneg _)
        have hx1 : 1 < x := by linarith
        have hf := show slotCount x u v B h ≤ (2 * logLog x ^ 20 / c) ^ (k + 1) by
            have hL : 0 < Real.log x := Real.log_pos hx1
            set e := c / logLog x ^ 20 with he
            have he0 : 0 < e := by positivity
            set D := h.primeFactors.filter fun q : ℕ => x ^ e < q with hD
            have hsub : (slotTuples x u v).filter (fun Q => ∏ i, Q i ∣ h) ⊆
                Fintype.piFinset fun _ => D := by
              intro Q hQ
              obtain ⟨hQs, hdvd⟩ := mem_filter.1 hQ
              refine Fintype.mem_piFinset.2 fun i => ?_
              have hQi := (mem_filter.1 (Fintype.mem_piFinset.1 (mem_filter.1 hQs).1 i)).2
              rw [hD, mem_filter, Nat.mem_primeFactors]
              refine ⟨⟨hQi.1, (Finset.dvd_prod_of_mem _ (mem_univ i)).trans hdvd, by omega⟩, ?_⟩
              exact lt_of_le_of_lt (Real.rpow_le_rpow_of_exponent_le hx1.le (hadm.1 i)) hQi.2
            calc _ ≤ _ := (show slotCount x u v B h ≤ ((slotTuples x u v).filter (fun Q => ∏ i, Q i ∣ h)).card by
                unfold slotCount
                rw [card_eq_sum_ones, Nat.cast_sum, Nat.cast_one]
                exact sum_le_sum fun Q _ => (hB _).2)
              _ ≤ (Fintype.piFinset fun _ => D).card := by exact_mod_cast card_le_card hsub
              _ = D.card ^ (k + 1) := by
                  simp
              _ ≤ _ := pow_le_pow_left₀ (Nat.cast_nonneg _) (by
                  have hprod_le : ∏ q ∈ D, (q : ℝ) ≤ h := by
                    have := Nat.le_of_dvd (by omega) (show ∏ q ∈ D, q ∣ h from (Finset.prod_dvd_prod_of_subset _ _ _ (filter_subset _ _)).trans
                          (Nat.prod_primeFactors_dvd h))
                    rw [← Nat.cast_prod]
                    exact_mod_cast this
                  have hlow : (x ^ e) ^ D.card ≤ ∏ q ∈ D, (q : ℝ) := by
                    rw [← prod_const]
                    exact Finset.prod_le_prod₀ (fun _ _ => by positivity) fun q hq =>
                      (mem_filter.1 hq).2.le
                  have hle : (x ^ e) ^ D.card ≤ x ^ 2 := by linarith
                  rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith), ← Real.rpow_natCast x 2] at hle
                  have := (Real.rpow_le_rpow_left_iff hx1).1 hle
                  rw [he] at this
                  rw [le_div_iff₀ hc]
                  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at this
                  grind) _
        have hC := show slotMean x u v B ≤ (∑ p ∈ primesIoc 1 x, (1 : ℝ) / p) ^ (k + 1) by
            have hu : ∀ i, 0 < u i := (fun i => lt_of_lt_of_le (by positivity) (hadm.1 i))
            have hv : ∑ i, v i ≤ 1 := (by
                  have := hadm.2
                  have : 0 ≤ c / logLog x ^ 20 := by positivity
                  linarith)
            set S : Fin (k + 1) → Finset ℕ := fun i =>
              (Finset.Iic ⌊x ^ v i⌋₊).filter fun q => q.Prime ∧ x ^ u i < q with hS
            refine (show slotMean x u v B ≤ ∏ i, ∑ q ∈ S i, (1 : ℝ) / q by
                rw [prod_univ_sum]
                unfold slotMean slotTuples
                refine (sum_le_sum fun Q _ => ?_).trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
                  fun Q _ _ => prod_nonneg fun _ _ => by positivity)
                rw [prod_div_distrib, prod_const_one]
                exact div_le_div_of_nonneg_right (hB _).2 (prod_nonneg fun _ _ => Nat.cast_nonneg _)).trans ?_
            by_cases hne : ∀ i, (S i).Nonempty
            · -- every slot is nonempty, so `0 < u i < v i` and `v i ≤ 1`
              rw [show (∑ p ∈ primesIoc 1 x, (1 : ℝ) / p) ^ (k + 1) =
                  ∏ _i : Fin (k + 1), ∑ p ∈ primesIoc 1 x, (1 : ℝ) / p by
                simp]
              refine Finset.prod_le_prod₀ (fun _ _ => sum_nonneg fun _ _ => by positivity) fun i _ => ?_
              refine sum_le_sum_of_subset_of_nonneg (fun q hq => ?_) fun _ _ _ => by positivity
              obtain ⟨hqI, hqp, -⟩ := mem_filter.1 hq
              exact mem_primesIoc_one.2 ⟨hqp, ((Nat.le_floor_iff (by positivity)).1 (mem_Iic.1 hqI)).trans (by
                  calc _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hx1.le ((fun i =>
                        (single_le_sum (fun j _ => (show ∀ i, 0 ≤ v i by
                            intro i
                            obtain ⟨q, hq⟩ := hne i
                            obtain ⟨hqI, -, hqu⟩ := mem_filter.1 hq
                            have := lt_of_lt_of_le hqu ((Nat.le_floor_iff (by positivity)).1 (mem_Iic.1 hqI))
                            have := (Real.rpow_lt_rpow_left_iff hx1).1 this
                            grind) j) (mem_univ i)).trans hv) i)
                    _ = x := Real.rpow_one x)⟩
            · push Not at hne
              obtain ⟨i, hi⟩ := hne
              rw [prod_eq_zero (mem_univ i) (by grind)]
              positivity
        have hsum := hE₂ x hx
        have hk3 : k + 1 ≤ 3 := by omega
        have hb1 : (2 * logLog x ^ 20 / c) ^ (k + 1) ≤ (2 * logLog x ^ 20 / c + 1) ^ 3 := by
          have h0 : 0 ≤ 2 * logLog x ^ 20 / c := by positivity
          calc _ ≤ _ :=
                pow_le_pow_left₀ h0 (by linarith) _
            _ ≤ (2 * logLog x ^ 20 / c + 1) ^ 3 := pow_le_pow_right₀ (by linarith) hk3
        have hs0 : 0 ≤ ∑ p ∈ primesIoc 1 x, (1 : ℝ) / p := by positivity
        have hb2 : (∑ p ∈ primesIoc 1 x, (1 : ℝ) / p) ^ (k + 1) ≤ (logLog x + E₂ + 1) ^ 3 := by
          calc (∑ p ∈ primesIoc 1 x, (1 : ℝ) / p) ^ (k + 1) ≤ (logLog x + E₂ + 1) ^ (k + 1) :=
                pow_le_pow_left₀ hs0 (by linarith) _
            _ ≤ (logLog x + E₂ + 1) ^ 3 := pow_le_pow_right₀ (by linarith) hk3
        unfold slotBound
        grind) h3

/-- `|P (f_𝔟 - C_𝔟)| ≤ 2^{K N'} (2/(1-q))^K 𝒩` on `[1, x²]`. -/
theorem abs_endpoint_le (hq₁ : q < 1) {K : ℕ} {CN c E₂ x : ℝ} {k : ℕ}
    {u v : Fin (k + 1) → ℝ} {B : (Fin k → ℕ) → ℝ}
    (hE : EndpointData q cw K CN x u v B (normBound q K CN c E₂ x))
    (hV : ∀ a, 1 / 10 ≤ a → 1 / 2 ≤ harmonicMass (band x a)) {h : ℕ} (h1 : 1 ≤ h)
    (hh : h ≤ x ^ 2) :
    |endpoint q cw K CN x u v B h| ≤ endBound q K CN c E₂ x := by
  have hq := hE.q_pos
  rw [endpoint_eq_sum q cw hq.ne' K CN x u v B]
  calc _ ≤ ∑ S ∈ clusterSets K (inertPerCluster K CN x),
        |markedWeight Finset.univ q (fun i => band x (distExponent K x S i)) h *
          monoRest q cw K x u v B S h| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _S ∈ clusterSets K (inertPerCluster K CN x),
          (2 / (1 - q)) ^ K * normBound q K CN c E₂ x := by
        refine sum_le_sum fun S hS => ?_
        rw [abs_mul]
        exact mul_le_mul ((show ∀ S ∈ clusterSets K (inertPerCluster K CN x), |markedWeight Finset.univ q (fun i => band x (distExponent K x S i)) h| ≤ (2 / (1 - q)) ^ K by
            intro S hS
            rw [markedWeight_eq_prod hq.ne', abs_prod]
            rw [show (2 / (1 - q)) ^ K = ∏ _i : Fin K, 2 / (1 - q) by
              rw [prod_const, card_univ, Fintype.card_fin]]
            refine prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i _ => ?_
            have hd : distIndex S i < inertPerCluster K CN x :=
              mem_range.1 (((mem_clusterSets.1 hS) i).2 (distIndex_mem ((mem_clusterSets.1 hS) i).1))
            have hwin := inertExponent_mem hE.one_le_K hE.logLog_pos hE.layout i.isLt hd
            have hVi := hV (distExponent K x S i) (by unfold distExponent; linarith)
            rw [abs_of_nonneg (bandWeight_nonneg hq _ _ _)]
            refine (bandWeight_le hq hq₁ _ _ _ (by linarith)).trans ?_
            rw [div_le_div_iff₀ (by nlinarith) (by linarith)]
            nlinarith) S hS) (hE.rest_le S hS h h1 hh) (abs_nonneg _) (by
          positivity)
    _ ≤ 2 ^ (K * inertPerCluster K CN x) * ((2 / (1 - q)) ^ K * normBound q K CN c E₂ x) := by
        rw [sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (card_clusterSets_le _ _) (by
          have := hE.norm_pos
          positivity)
    _ = endBound q K CN c E₂ x := by unfold endBound; ring
