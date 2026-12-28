module

public import Erdos408.Extraction.Allocation.Analytic
public import Erdos408.Extraction.Allocation.Budget
public import Erdos408.Extraction.Allocation.Decomposition
public import Erdos408.Extraction.Allocation.MainTerm
public import Erdos408.Extraction.Allocation.Regroup

/-!
# Assembly of E6–E8 at one scale

At a large `x`, given the two-sided estimate, the facts about the groups and
bands, the budgets, and the two analytic inputs (`exists_failure_mass_le`,
`exists_sum_proxyCore_sq_le`) at that `x`, the four pieces of the
decomposition are each `O((x/L) L^{-c'})`:

* the signed expansion: at most `L^4` terms, each `x C* L^{-5-c'}`;
* the clipping error: `L^{c'} · x L^{C₅} / L^{C₅ + 1 + 2c'}`;
* the candidate squares: `L^{c'} √(x L^{-2-4c'-C₅} · x L^{C₅})`;
* the failed patterns: `L^{c'} · C₃ (x/L) L^{-2c'}`.
-/

public section

namespace Erdos408

open Finset Real

variable {q cw : ℝ} (hq : 0 < q) (hq₁ : q < 1) (hcw : 0 < cw) (hcw₁ : cw ≤ (1 - q) ^ 2 / 3) {K : ℕ} {CN c : ℝ}
include hq hq₁ hcw hcw₁

/-- The endpoint bound at one scale: `|Φ(w/x) P(w) (f_𝔟 - C_𝔟)(w)| ≤ B_d`. -/
lemma abs_endpoint_le_at {κ CΦ } {M } (hκ : 1 < κ)
    (hc : 0 < c) {x : ℝ} {k : ℕ} (hbands : BandFacts K CN x)
    (hmassband : ∀ a, 11 / 100 ≤ a → 1 / 2 ≤ harmonicMass (band x a))
    (hH : ∑ p ∈ primesIoc (x ^ (c / logLog x ^ 20)) x, (1 : ℝ) / p ≤ logLog x)
    (hx : 1 < x) (hxκ : κ ≤ x) (hT : 1 ≤ logLog x) (hk : k ≤ 2) {u v }
    {B : (Fin k → ℕ) → ℝ} {Φ } (hadm : AdmissibleSlots c x u v)
    (hB : ∀ Q, 0 ≤ B Q ∧ B Q ≤ 1) (hΦ : IsCutoff κ CΦ M x Φ) :
    ∀ w ∈ Icc 1 ⌊κ * x⌋₊, |Φ (w / x) * endpoint q cw K CN x u v B w| ≤
      |M 0| * ((2 * logLog x ^ 20 / c + 1) ^ 3 + logLog x ^ 3) := by
  set T := logLog x
  have hκ0 : 0 < κ := by linarith
  intro w hw
  obtain ⟨hw1, hwN⟩ := mem_Icc.1 hw
  have hε : 0 < c / T ^ 20 := by positivity
  have hslot := show |slotCount x u v B w - slotMean x u v B| ≤ (2 / (c / T ^ 20) + 1) ^ 3 + T ^ 3 by
      have hκ := (Real.log_le_log hκ0 hxκ)
      have hu := hadm.1
      have hv : ∑ i, v i ≤ 1 := (by
          linarith [hadm.2])
      have hnx : (w : ℝ) ≤ κ * x := ((Nat.le_floor_iff (by positivity)).1 hwN)
      have hx0 : 0 < x := by linarith
      have hL : 0 < Real.log x := Real.log_pos hx
      have hn0 : w ≠ 0 := by omega
      set D := w.primeFactors.filter fun p : ℕ => x ^ (c / T ^ 20) < (p : ℝ)
      have hD : (D.card : ℝ) ≤ 2 / (c / T ^ 20) := by
        have hlog := Real.log_le_log (by positivity) ((show ((x ^ (c / T ^ 20)) ^ D.card : ℝ) ≤ w by
            calc _ = ∏ _p ∈ D, x ^ (c / T ^ 20) := by simp
              _ ≤ ∏ p ∈ D, (p : ℝ) :=
                  prod_le_prod₀ (fun _ _ => by positivity) fun p hp => (mem_filter.1 hp).2.le
              _ = (∏ p ∈ D, p : ℕ) := by push_cast; rfl
              _ ≤ w := by exact_mod_cast Nat.le_of_dvd (by omega) ((prod_dvd_prod_of_subset _ _ _ (filter_subset _ _)).trans (Nat.prod_primeFactors_dvd w))).trans hnx)
        rw [Real.log_pow, Real.log_rpow hx0, Real.log_mul hκ0.ne' hx0.ne'] at hlog
        rw [le_div_iff₀ hε]
        nlinarith
      have hf0 : 0 ≤ slotCount x u v B w := sum_nonneg fun Q _ => (hB _).1
      have hf : slotCount x u v B w ≤ (2 / (c / T ^ 20) + 1) ^ 3 := by
        calc slotCount x u v B w
            ≤ ((slotTuples x u v).filter fun Q => ∏ i, Q i ∣ w).card := by
              rw [slotCount, card_eq_sum_ones, Nat.cast_sum]
              exact sum_le_sum fun Q _ => by grind
          _ ≤ (Fintype.piFinset fun _ => D).card := by
              refine Nat.cast_le.2 (card_le_card fun Q hQ => ?_)
              obtain ⟨hQ, hdvd⟩ := mem_filter.1 hQ
              refine Fintype.mem_piFinset.2 fun i => mem_filter.2 ⟨?_, ?_⟩
              · exact Nat.mem_primeFactors.2 ⟨(mem_slotTuples hx.le hQ i).1,
                  (dvd_prod_of_mem _ (mem_univ i)).trans hdvd, hn0⟩
              · exact lt_of_le_of_lt (rpow_le_rpow_of_exponent_le hx.le (hu i))
                  (mem_slotTuples hx.le hQ i).2.1
          _ = (D.card : ℝ) ^ (k + 1) := by simp
          _ ≤ (2 / (c / T ^ 20) + 1) ^ (k + 1) := by gcongr; linarith
          _ ≤ (2 / (c / T ^ 20) + 1) ^ 3 := pow_le_pow_right₀ (by linarith)
              (by omega)
      have hC0 : 0 ≤ slotMean x u v B :=
        sum_nonneg fun Q hQ => div_nonneg (hB _).1 (prod_nonneg fun i _ => Nat.cast_nonneg _)
      have hC : slotMean x u v B ≤ T ^ 3 := by
        calc slotMean x u v B
            ≤ ∑ Q ∈ slotTuples x u v, ∏ i, (1 : ℝ) / Q i := by
              refine sum_le_sum fun Q hQ => ?_
              rw [prod_div_distrib, prod_const_one]
              have : 0 < ∏ i, (Q i : ℝ) :=
                prod_pos fun i _ => by exact_mod_cast (mem_slotTuples hx.le hQ i).1.pos
              exact div_le_div_of_nonneg_right (hB _).2 this.le
          _ ≤ ∑ Q ∈ Fintype.piFinset fun _ => primesIoc (x ^ (c / T ^ 20)) x,
                ∏ i, (1 : ℝ) / Q i := by
              refine sum_le_sum_of_subset_of_nonneg (fun Q hQ => Fintype.mem_piFinset.2 fun i => ?_)
                fun Q _ _ => prod_nonneg fun i _ => by positivity
              obtain ⟨hp, hlo, hhi⟩ := mem_slotTuples hx.le hQ i
              -- every upper slot coordinate is at most `1`
              have hvl : ∀ l, 0 ≤ v l := by
                intro l
                obtain ⟨-, hlo', hhi'⟩ := mem_slotTuples hx.le hQ l
                have := hlo'.trans_le hhi'
                have := (rpow_lt_rpow_left_iff hx).1 this
                grind
              refine mem_primesIoc.2 ⟨hp, ?_, hhi.trans ?_⟩
              · exact lt_of_le_of_lt (rpow_le_rpow_of_exponent_le hx.le (hu i)) hlo
              · simpa using rpow_le_rpow_of_exponent_le hx.le ((single_le_sum (fun l _ => hvl l) (mem_univ i)).trans hv)
          _ = (∑ p ∈ primesIoc (x ^ (c / T ^ 20)) x, (1 : ℝ) / p) ^ (k + 1) := by
              rw [← prod_univ_sum (t := fun _ => primesIoc (x ^ (c / T ^ 20)) x) (f := fun _ p => (1 : ℝ) / p),
                prod_const, card_univ, Fintype.card_fin]
          _ ≤ _ := by gcongr
          _ ≤ T ^ 3 := pow_le_pow_right₀ hT (by omega)
      grind
  rw [show 2 / (c / T ^ 20) = 2 * T ^ 20 / c by field_simp] at hslot
  have hP := show 0 ≤ inertPoly q cw K CN x w ∧ inertPoly q cw K CN x w ≤ 1 by
      have hf : ∀ c ∈ range K, ∀ i ∈ range (inertPerCluster K CN x),
          0 ≤ 1 - cw * bandWeight q x (inertExponent K x c i) w ∧
            1 - cw * bandWeight q x (inertExponent K x c i) w ≤ 1 := by
        intro c hc i hi
        have hV := (fun c hc i hi => hmassband _ (hbands.1 (c, i) (mem_product.2 ⟨hc, hi⟩)).1) c hc i hi
        rw [bandWeight, Finset.univ_unique, markedWeight_singleton]
        set V := harmonicMass (band x (inertExponent K x c i))
        set ω := primeCount (band x (inertExponent K x c i)) w
        have hw0 : 0 ≤ ω * q ^ ((ω : ℤ) - 1) / V := by positivity
        have hw : ω * q ^ ((ω : ℤ) - 1) / V ≤ 2 / (1 - q) := by
          rw [div_le_iff₀ (by linarith)]
          have := natCast_mul_zpow_le hq hq₁ ω
          have h1 : 1 / (1 - q) ≤ 2 / (1 - q) * V := by
            rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith), one_div_mul_cancel (by linarith)]
            linarith
          linarith
        have : cw * (2 / (1 - q)) ≤ 1 := by
          rw [mul_div_assoc', div_le_one (by linarith)]
          nlinarith
        constructor
        · nlinarith
        nlinarith
      have hc : ∀ c ∈ range K,
          0 ≤ 1 - ∏ i ∈ range (inertPerCluster K CN x),
            (1 - cw * bandWeight q x (inertExponent K x c i) w) ∧
          1 - ∏ i ∈ range (inertPerCluster K CN x),
            (1 - cw * bandWeight q x (inertExponent K x c i) w) ≤ 1 := by
        intro c hc
        have h0 := prod_nonneg fun i hi => (hf c hc i hi).1
        have h1 := prod_le_one₀ (fun i hi => (hf c hc i hi).1) fun i hi => (hf c hc i hi).2
        grind
      exact ⟨prod_nonneg fun c hc' => (hc c hc').1,
        prod_le_one₀ (fun c hc' => (hc c hc').1) fun c hc' => (hc c hc').2⟩
  rw [endpoint, abs_mul, abs_mul, abs_of_nonneg hP.1]
  calc _
      ≤ _ :=
        mul_le_mul (show |Φ _| ≤ |M 0| by
            have := hΦ.2.2.2 0 (w / x)
            simp only [iteratedDeriv_zero, Nat.cast_zero, mul_zero, rpow_zero, mul_one] at this
            grind) (mul_le_mul hP.2 hslot (abs_nonneg _) zero_le_one)
          (mul_nonneg hP.1 (abs_nonneg _)) (abs_nonneg _)
    _ = _ := by ring

/-- The signed expansion at one scale: `L^4` terms of size `x C* L^{-5-c'}`. -/
lemma abs_expansion_le_at {κ CΦ γ } {M } (hκ : 1 < κ)
    {c₁ c₂ c' C₅ Cs } (hc₁ : 0 < c₁) (hc₁' : c₁ ≤ 1 / 4) {x : ℝ} {k j : ℕ}
    (hbody : TwoSidedBody q (1 / 2) c₂ 1 (1 / 2) 3 (11 / 100) (39 / 200) K (max CN 0) c k
      (C₅ + 1 + 2 * c') κ (max CΦ 0) (fun r => κ * M r + r * M (r - 1)) (5 + c') Cs x)
    (hgroups : GroupFacts x) (hbands : BandFacts K CN x) (hx : 1 < x) (hT : 1 ≤ logLog x)
    (hγ : 1 ≤ x ^ γ) (hj1 : 1 ≤ j)
    (hterms : 4 ^ (2 * logLog x) *
        (2 ^ K * 2 ^ (K + max CN 0 * logLogLog x)) ≤ Real.log x ^ (4 : ℝ))
    {u v } {B : (Fin k → ℕ) → ℝ} {Φ }
    (hadm : AdmissibleSlots c x u v) (hB : ∀ Q, 0 ≤ B Q ∧ B Q ≤ 1)
    (hΦ : IsCutoff κ CΦ M x Φ) :
    |∑ w ∈ Icc 1 ⌊κ * x⌋₊, Φ (w / x) * endpoint q cw K CN x u v B w *
        min (proxyCore x γ j (w + 1)) (Real.log x ^ (C₅ + 1 + 2 * c')) * successProb c₁ c₂ x w| ≤
      |Cs| * (x / Real.log x * Real.log x ^ (-c')) := by
  set L := Real.log x with hLdef
  set Λ := L ^ (C₅ + 1 + 2 * c')
  have hx0 : 0 < x := by linarith
  have hL : 0 < L := Real.log_pos hx
  have hmain := show ∑ w ∈ Icc 1 ⌊κ * x⌋₊, Φ (w / x) * endpoint q cw K CN x u v B w * (fun n => min (proxyCore x γ j n) Λ) (w + 1) * successProb c₁ c₂ x w = ∑ i ∈ patternIndex c₂ x, ∑ m ∈ monomialIndex K CN x, expansionCoeff c₁ cw i m * x * twoSidedSum q K x κ Φ m.2 u v B (fun n => min (proxyCore x γ j n) Λ) (i.1 ∪ i.2) by
      rw [sum_congr rfl (show ∀ w ∈ Icc 1 ⌊κ * x⌋₊, Φ (w / x) * endpoint q cw K CN x u v B w * (fun n => min (proxyCore x γ j n) Λ) (w + 1) * successProb c₁ c₂ x w = ∑ i ∈ patternIndex c₂ x, ∑ m ∈ monomialIndex K CN x, expansionCoeff c₁ cw i m * x * ((fun y => y * Φ y) (w / x) / w * (markedWeight Finset.univ q (fun i => band x (monomialExponents K x m.2 i)) w * (slotCount x u v B w - slotMean x u v B)) * (fun n => min (proxyCore x γ j n) Λ) (w + 1) * markedWeight (i.1 ∪ i.2) (1 / 2) id w * markedWeight (i.1 ∪ i.2) (1 / 2) id (w + 1)) by
          intro w hw
          have hw0 : (w : ℝ) ≠ 0 := by
            have := (mem_Icc.1 hw).1
            positivity
          have hΦw : Φ (w / x) = x * (w / x * Φ (w / x) / w) := by
            field_simp
          rw [successProb_eq, sum_sigma', endpoint, inertPoly_eq_sum, sum_sigma']
          simp only [sum_mul, mul_sum]
          rw [patternIndex, monomialIndex]
          apply Finset.sum_congr rfl
          intro i _
          apply Finset.sum_congr rfl
          intro m _
          rw [inertMonomial_eq q hq.ne', expansionCoeff]
          conv_lhs => rw [hΦw]
          simp only [monomialExponents]
          ring), sum_comm]
      refine sum_congr rfl fun i _ => ?_
      rw [sum_comm]
      refine sum_congr rfl fun m _ => ?_
      rw [twoSidedSum, mul_sum]
      rfl
  have hexp := abs_sum_expansion_le (c₂ := c₂) (K := K) (CN := CN) hc₁.le (by linarith) hcw.le
    (by nlinarith) hx0.le (R := Cs * L ^ (-(5 + c')))
    (F := fun i m => twoSidedSum q K x κ Φ m.2 u v B (fun n => min (proxyCore x γ j n) Λ)
      (i.1 ∪ i.2))
    (fun i hi m hm => by
      obtain ⟨hP, hQ⟩ := mem_sigma.1 hi
      obtain ⟨hP, hmany⟩ := mem_filter.1 hP
      obtain ⟨hU, hS⟩ := mem_sigma.1 hm
      have hPQ : i.1 ∪ i.2 ⊆ candidateGroups x :=
        by grind
      refine abs_twoSidedSum_le hbody hgroups hbands hx hT hγ hj1 hκ hadm hB hΦ hPQ ?_ ?_ ?_
      · refine hmany.1.trans ?_
        exact_mod_cast card_le_card (inter_subset_inter_right subset_union_left)
      · refine hmany.2.trans ?_
        exact_mod_cast card_le_card (inter_subset_inter_right subset_union_left)
      grind)
  set X := x / L * L ^ (-c') with hX
  have hrp : ∀ a b : ℝ, L ^ a * L ^ b = L ^ (a + b) := fun a b => (rpow_add hL a b).symm
  have hXe : ∀ a : ℝ, a = -c' - 1 → x * L ^ a = X := by
    intro a ha
    rw [ha, rpow_sub_one hL.ne', hX]
    ring
  have hcard := show ((patternIndex c₂ x).card : ℝ) * (monomialIndex K CN x).card ≤ Real.log x ^ (4 : ℝ) by
      set T := logLog x
      obtain ⟨-, -, -, -, hcs, hcb, -⟩ := hgroups
      have h1 : (patternIndex c₂ x).card ≤ (4 : ℝ) ^ (2 * T) := by
        calc _ ≤ 4 ^ (candidateGroups x).card := by
              exact_mod_cast by
                  rw [patternIndex, card_sigma]
                  calc _
                      ≤ ∑ _P ∈ (candidateGroups x).powerset, 2 ^ (candidateGroups x).card := by
                        refine (sum_le_sum_of_subset (filter_subset _ _)).trans (sum_le_sum fun P _ => ?_)
                        rw [card_powerset]
                        exact Nat.pow_le_pow_right (by norm_num) (card_le_card sdiff_subset)
                    _ = 4 ^ (candidateGroups x).card := by
                        rw [sum_const, card_powerset, smul_eq_mul, ← mul_pow]
                        norm_num
          _ = (4 : ℝ) ^ ((candidateGroups x).card : ℝ) := by simp
          _ ≤ _ := rpow_le_rpow_of_exponent_le (by norm_num) (by
              have : ((candidateGroups x).card : ℝ) ≤ (smallGroups x).card + (bigGroups x).card := by
                exact_mod_cast card_union_le (smallGroups x) (bigGroups x)
              linarith)
      have h2 : (monomialIndex K CN x).card ≤
          2 ^ K * (2 : ℝ) ^ (K + max CN 0 * logLogLog x) := by
        calc _
            ≤ ((2 ^ K * 2 ^ (K * inertPerCluster K CN x) : ℕ) : ℝ) := by
              exact_mod_cast by
                  rw [monomialIndex, card_sigma]
                  calc ∑ U ∈ (range K).powerset, (U ×ˢ range (inertPerCluster K CN x)).powerset.card
                      ≤ ∑ _U ∈ (range K).powerset, 2 ^ (K * inertPerCluster K CN x) := by
                        refine sum_le_sum fun U hU => ?_
                        rw [card_powerset, card_product, card_range]
                        refine Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_right _ ?_)
                        simpa using card_le_card (mem_powerset.1 hU)
                    _ = _ := by simp
          _ = 2 ^ K * (2 : ℝ) ^ ((K * inertPerCluster K CN x : ℕ) : ℝ) := by
              rw [rpow_natCast]
              push_cast
              ring
          _ ≤ _ := by
              gcongr
              · norm_num
              · exact hbands.2.2
      nlinarith
  rw [hmain]
  refine hexp.trans ?_
  calc _
      ≤ _ :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (le_abs_self _) (rpow_pos_of_pos hL _).le) hx0.le) (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_right hcard (mul_nonneg hx0.le (mul_nonneg (abs_nonneg _) (rpow_pos_of_pos hL _).le))
    _ = |Cs| * (x * L ^ ((4 : ℝ) + -(5 + c'))) := by grind
    _ = |Cs| * X := by grind

/-- E6–E8 at one large `x`. -/
theorem abs_proxySum_le_at {Ch κ CΦ } {M } (hκ : 1 < κ)
    (hc : 0 < c) {c₁ c₂ c' C₃ C₅ Cs } (hc₁ : 0 < c₁) (hc₁' : c₁ ≤ 1 / 4) {x : ℝ} {k j : ℕ}
    (hbody : TwoSidedBody q (1 / 2) c₂ 1 (1 / 2) 3 (11 / 100) (39 / 200) K (max CN 0) c k
      (C₅ + 1 + 2 * c') κ (max CΦ 0) (fun r => κ * M r + r * M (r - 1)) (5 + c') Cs x)
    (hgroups : GroupFacts x) (hbands : BandFacts K CN x)
    (hmassband : ∀ a, 11 / 100 ≤ a → 1 / 2 ≤ harmonicMass (band x a))
    (hH : ∑ p ∈ primesIoc (x ^ (c / logLog x ^ 20)) x, (1 : ℝ) / p ≤ logLog x)
    (hx : 1 < x) (hxκ : κ ≤ x) (hT : 1 ≤ logLog x)
    (hBd : |M 0| * ((2 * logLog x ^ 20 / c + 1) ^ 3 + logLog x ^ 3) ≤ Real.log x ^ c')
    (hterms : 4 ^ (2 * logLog x) *
        (2 ^ K * 2 ^ (K + max CN 0 * logLogLog x)) ≤ Real.log x ^ (4 : ℝ))
    (hsq : (κ * x + 1) * Real.exp (- Real.log x ^ (28 / 100 : ℝ)) * (6 * logLog x) ≤
      x * Real.log x ^ (-(2 + 4 * c' + C₅)))
    (hfail : ∑ w ∈ Icc 1 ⌊κ * x⌋₊ with x / κ ≤ (w : ℕ),
        proxyCoeff x (presieveExponent c Ch x) j (w + 1) * failureProb c₁ c₂ x w ≤
      C₃ * (x / Real.log x) * Real.log x ^ (-(2 * c')))
    (hcore : ∑ w ∈ Icc 1 ⌊κ * x⌋₊, proxyCore x (presieveExponent c Ch x) j (w + 1) ^ 2 ≤
      x * Real.log x ^ C₅)
    (hk : k ≤ 2) {u v } {B : (Fin k → ℕ) → ℝ} {Φ }
    (hadm : AdmissibleSlots c x u v) (hB : ∀ Q, 0 ≤ B Q ∧ B Q ≤ 1)
    (hΦ : IsCutoff κ CΦ M x Φ) (hj : 2 ≤ j) :
    |proxySum q cw K CN x (presieveExponent c Ch x) κ j Φ u v B| ≤
      (|Cs| + |C₃| + 2) * (x / Real.log x) * Real.log x ^ (-c') := by
  set L := Real.log x with hLdef
  set T := logLog x with hTdef
  set γ := presieveExponent c Ch x
  set N := ⌊κ * x⌋₊
  set Λ := L ^ (C₅ + 1 + 2 * c')
  set Bd := |M 0| * ((2 * T ^ 20 / c + 1) ^ 3 + T ^ 3)
  have hx0 : 0 < x := by linarith
  have hκ0 : 0 < κ := by linarith
  have hL : 0 < L := Real.log_pos hx
  have hL1 : 1 ≤ L := by
    have := Real.log_le_sub_one_of_pos hL
    rw [hTdef, logLog] at hT
    linarith
  have hγ0 : 0 ≤ γ := by
    simp only [γ, presieveExponent]
    positivity
  have hγ := one_le_rpow hx.le hγ0
  have hj1 : 1 ≤ j := by omega
  have hΛ : 0 < Λ := rpow_pos_of_pos hL _
  have hBdL := hBd
  have hA : ∀ w ∈ Icc 1 N, 0 ≤ proxyCoeff x γ j (w + 1) ∧
      proxyCoeff x γ j (w + 1) ≤ proxyCore x γ j (w + 1) := by
    intro w _
    rw [proxyCoeff_eq x γ j (by omega)]
    have h1 := proxyCore_nonneg hj1 hγ (w + 1)
    exact ⟨mul_nonneg h1 (allocationFactor_nonneg x j (w + 1)), mul_le_of_le_one_right h1 (allocationFactor_le_one x hj1 (w + 1))⟩
  have hcoin := fun w g hg => successCoin_mem hc₁.le hc₁' (hgroups.1 g hg).1 w
  -- the decomposition
  rw [show proxySum q cw K CN x γ κ j Φ u v B = ∑ w ∈ Icc 1 ⌊κ * x⌋₊, Φ (w / x) * endpoint q cw K CN x u v B w * proxyCoeff x γ j (w + 1) by
      set box := Fintype.piFinset fun _ : Fin j => Icc 1 ⌊κ * x + 1⌋₊
      set G : (Fin j → ℕ) → ℝ := fun m =>
        Φ _ * endpoint q cw K CN x u v B (∏ i, m i - 1) *
          ∏ i, strippedProxy x γ j (m i)
      rw [proxySum, ← sum_filter_of_ne (show ∀ m ∈ box, G m ≠ 0 → ∏ i, m i - 1 ∈ Icc 1 ⌊κ * x⌋₊ by
          intro m _ hm
          obtain ⟨h1, h2⟩ := hΦ.2.2.1 _ (show Φ (((∏ i, m i : ℕ) - 1 : ℝ) / x) ≠ 0 by grind)
          have hpos : 0 < ((∏ i, m i : ℕ) - 1 : ℝ) / x := lt_of_lt_of_le (inv_pos.2 hκ0) h1
          have hgt : (1 : ℝ) < (∏ i, m i : ℕ) := by
            have := (div_pos_iff_of_pos_right hx0).1 hpos
            linarith
          have hgt' : 1 < ∏ i, m i := by exact_mod_cast hgt
          rw [mem_Icc]
          refine ⟨by omega, Nat.le_floor ?_⟩
          rw [Nat.cast_sub hgt'.le, Nat.cast_one]
          rwa [div_le_iff₀ hx0] at h2), ← sum_fiberwise_of_maps_to (t := Icc 1 ⌊κ * x⌋₊)
        (g := fun m => ∏ i, m i - 1) (f := G) fun m hm => (mem_filter.1 hm).2]
      refine sum_congr rfl fun w hw => ?_
      have hw1 : 1 ≤ w := by grind
      rw [show (box.filter fun m => ∏ i, m i - 1 ∈ Icc 1 ⌊κ * x⌋₊).filter (fun m => ∏ i, m i - 1 = w) = Nat.finMulAntidiag j (w + 1) by
          ext m
          simp only [mem_filter, Nat.mem_finMulAntidiag, box, Fintype.mem_piFinset]
          constructor
          · grind
          · rintro ⟨h, -⟩
            have hm := Nat.mem_finMulAntidiag.2 ⟨h, by omega⟩
            refine ⟨⟨fun i => mem_Icc.2 ⟨Nat.pos_of_ne_zero (Nat.ne_zero_of_mem_finMulAntidiag hm i),
              (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_finMulAntidiag hm i)).trans (by
                  rw [Nat.floor_add_one (by positivity)]
                  grind)⟩, ?_⟩, ?_⟩
            · grind
            · omega, proxyCoeff, mul_sum]
      refine sum_congr rfl fun m hm => ?_
      simp only [G, Nat.prod_eq_of_mem_finMulAntidiag hm, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]]
  have hdec := abs_sum_le_of_decomp (W := Icc 1 N)
    (F := fun w => Φ _ * endpoint q cw K CN x u v B w)
    (Aw := fun w => proxyCoeff x γ j (w + 1)) (Gt := fun w => proxyCore x γ j (w + 1))
    (S := successProb c₁ c₂ x) (Fl := failureProb c₁ c₂ x) (Λ := Λ)
    (fun w => ∃ p ∈ candidatePrimes x, p * p ∣ w + 1) (fun w => x / κ ≤ w) (by positivity) hΛ
    (abs_endpoint_le_at hq hq₁ hcw hcw₁ hκ hc hbands hmassband hH hx hxκ hT hk hadm hB hΦ) (by
        intro w _ hw
        by_contra h
        have h1 := (hΦ.2.2.1 _ (left_ne_zero_of_mul h)).1
        rw [inv_eq_one_div, div_le_div_iff₀ hκ0 hx0, one_mul] at h1
        exact hw (by rw [div_le_iff₀ hκ0]; linarith)) hA (by
        intro w _ hw
        rw [proxyCoeff_eq x γ j (by omega), allocationFactor_eq_one x hj1, mul_one]
        by_contra h
        exact hw (by
            rw [Nat.squarefree_iff_prime_squarefree] at h
            push Not at h
            obtain ⟨p, hp, hpp⟩ := h
            refine ⟨p, mem_of_mem_primeFactors_keepPrimes (Nat.mem_primeFactors.2
              ⟨hp, (dvd_mul_right p p).trans hpp, keepPrimes_ne_zero _ _⟩), hpp.trans ?_⟩
            exact ⟨stripPrimes _ (w + 1), by rw [mul_comm, stripPrimes_mul_keepPrimes _ (by omega)]⟩)) (fun w _ => by
            have hs := (hcoin w)
            have h₁ : 0 ≤ successProb c₁ c₂ x w :=
              sum_nonneg fun _ hP => patternWeight_nonneg hs (mem_powerset.1 (mem_filter.1 hP).1)
            have h₂ : 0 ≤ failureProb c₁ c₂ x w :=
              sum_nonneg fun _ hP => patternWeight_nonneg hs (mem_powerset.1 (mem_filter.1 hP).1)
            grind [successProb_add_failureProb])
    (fun w _ => successProb_add_failureProb c₁ c₂ x w) (fun w _ => failureProb_nonneg (hcoin w))
  -- the signed expansion
  have hmainb := abs_expansion_le_at hq hq₁ hcw hcw₁ hκ hc₁ hc₁' hbody hgroups hbands hx hT hγ
    hj1 hterms hadm hB hΦ 
  set X := x / L * L ^ (-c') with hX
  have hrp := fun a b => (rpow_add hL a b).symm
  have hXe : ∀ a : ℝ, a = -c' - 1 → x * L ^ a = X := by
    intro a ha
    rw [ha, rpow_sub_one hL.ne', hX]
    ring
  have hbadc := by
      set L := Real.log x
      set T := logLog x
      set N := ⌊κ * x⌋₊
      have h1 := card_filter_sq_dvd_le (candidatePrimes x) N
      have hsum := sum_one_div_candidatePrimes_le hL1 hgroups
      set e := Real.exp (- L ^ (28 / 100 : ℝ)) with he
      have he0 : 0 ≤ e := by positivity
      calc _ ≤ _ := h1
        _ ≤ ∑ p ∈ candidatePrimes x, (κ * x + 1) * e * (1 / p) := sum_le_sum (by
            intro p hp
            have hp1 : Real.exp (L ^ (28 / 100 : ℝ)) ≤ p := hgroups.2.2.2.2.2.2 p hp
            have hp0 : (0 : ℝ) < p := lt_of_lt_of_le (exp_pos _) hp1
            have hinv : 1 / (p : ℝ) ≤ e := by
              rw [one_div, he, exp_neg]
              gcongr
            have h1p : 0 ≤ 1 / (p : ℝ) := by positivity
            rw [show ((N : ℝ) + 1) / (p * p) = ((N : ℝ) + 1) * (1 / p) * (1 / p) by ring]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul (by
                  have := Nat.floor_le (show 0 ≤ κ * x by positivity)
                  linarith) hinv h1p (by positivity)) h1p)
        _ = (κ * x + 1) * e * ∑ p ∈ candidatePrimes x, (1 : ℝ) / p := by rw [mul_sum]
        _ ≤ (κ * x + 1) * e * (6 * T) := mul_le_mul_of_nonneg_left hsum (by positivity)
        _ ≤ _ := hsq
  -- the clipping error
  have hclip : Bd * (∑ w ∈ Icc 1 N, proxyCore x γ j (w + 1) ^ 2) / Λ ≤ X := by
    rw [div_le_iff₀ hΛ]
    calc Bd * ∑ w ∈ Icc 1 N, proxyCore x γ j (w + 1) ^ 2 ≤ L ^ c' * (x * L ^ C₅) :=
          mul_le_mul hBdL hcore (sum_nonneg fun w _ => sq_nonneg _) (rpow_pos_of_pos hL _).le
      _ = x * (L ^ (-c' - 1) * L ^ (C₅ + 1 + 2 * c')) := by
          grind
      _ = X * Λ := by grind
  have hsqb : Bd * ∑ w ∈ Icc 1 N with ∃ p ∈ candidatePrimes x, p * p ∣ w + 1,
      proxyCore x γ j (w + 1) ≤ X := by
    set Y := x * L ^ (-1 - 2 * c') with hYdef
    have hcore0 : 0 ≤ ∑ w ∈ Icc 1 N, proxyCore x γ j (w + 1) ^ 2 :=
      sum_nonneg fun w _ => sq_nonneg _
    calc _ ≤ _ := mul_le_mul hBdL (show ∑ w ∈ Icc 1 N with ∃ p ∈ candidatePrimes x, p * p ∣ w + 1, proxyCore x γ j (w + 1) ≤ Y from (sum_filter_le_sqrt (s := Icc 1 N) (f := fun w => proxyCore x γ j (w + 1))
              (fun w => ∃ p ∈ candidatePrimes x, p * p ∣ w + 1)).trans ((Real.sqrt_le_sqrt (show (((Icc 1 N).filter fun w => ∃ p ∈ candidatePrimes x, p * p ∣ w + 1).card : ℝ) * ∑ w ∈ Icc 1 N, proxyCore x γ j (w + 1) ^ 2 ≤ Y ^ 2 by
            have h1 := mul_le_mul hbadc hcore hcore0 (by positivity)
            refine h1.trans (le_of_eq ?_)
            rw [show Y ^ 2 = x * x * (L ^ (-1 - 2 * c') * L ^ (-1 - 2 * c')) by ring,
              show x * L ^ (-(2 + 4 * c' + C₅)) * (x * L ^ C₅) =
                x * x * (L ^ (-(2 + 4 * c' + C₅)) * L ^ C₅) by ring, hrp, hrp]
            ring_nf)).trans (by rw [Real.sqrt_sq (by positivity)]))) (sum_nonneg fun w _ => proxyCore_nonneg hj1 hγ _) (by positivity)
      _ = x * L ^ (-c' - 1) := by
          rw [hYdef, mul_left_comm, hrp]
          ring_nf
      _ = X := hXe _ rfl
  -- the failed patterns
  have hfailb : Bd * ∑ w ∈ Icc 1 N with x / κ ≤ (w : ℕ),
      proxyCoeff x γ j (w + 1) * failureProb c₁ c₂ x w ≤ |C₃| * X := by
    calc _ ≤ _ :=
          mul_le_mul hBdL (hfail.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) (div_nonneg hx0.le hL.le))
                (rpow_pos_of_pos hL _).le)) (sum_nonneg fun w hw => mul_nonneg (hA w (mem_filter.1 hw).1).1
                (failureProb_nonneg (hcoin w))) (rpow_pos_of_pos hL _).le
      _ = |C₃| * (x / L * (L ^ c' * L ^ (-(2 * c')))) := by ring
      _ = |C₃| * X := by rw [hrp, hX]; ring_nf
  -- combine
  grind
