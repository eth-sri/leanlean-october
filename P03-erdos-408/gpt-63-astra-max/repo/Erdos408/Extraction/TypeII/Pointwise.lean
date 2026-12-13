module

public import Erdos408.Extraction.TypeII.Strip

/-!
# The composite and proxy sums as telescoping sums

`Comp_j`, the unstripped proxy sum `Prox_j^0` and `Prox_j` are sums over `m ∈ [1, M]^j` of
`Ψ(∏ m) ∏ w(m_i)` with `w` the prime weight, `a_j^0` and `a_j`. Telescoping one factor at a
time turns `Comp_j - Prox_j^0` into `j` steps with coefficient `[prime, > x^γ] - a_j^0`, and
`Prox_j^0 - Prox_j` into `j` steps with coefficient `a_j^0 - a_j`.
-/

@[expose] public section

namespace Erdos408.TypeII

section
open Finset

section
variable (q cw : ℝ) (K : ℕ) (CN x γ κ : ℝ) (j : ℕ) (Φ : ℝ → ℝ) {k : ℕ} (u v : Fin (k + 1) → ℝ)
  (B : (Fin k → ℕ) → ℝ)

/-- The composite sum as a tuple sum over `[1, M]^j` with prime weights. -/
theorem compositeSum_eq :
    compositeSum q cw K CN x γ κ j Φ u v B =
      ∑ m ∈ Fintype.piFinset fun _ : Fin j => Icc 1 ⌊κ * x + 1⌋₊,
        cutPsi Φ (endpoint q cw K CN x u v B) x (∏ i, m i) * ∏ i, primeWeight x γ (m i) := by
  unfold compositeSum
  have hsub : Fintype.piFinset (fun _ : Fin j => primesIcc (x ^ γ) <| κ * x + 1) ⊆
      Fintype.piFinset (fun _ : Fin j => Icc 1 ⌊κ * x + 1⌋₊) := by
    refine Fintype.piFinset_subset _ _ fun i p hp => ?_
    obtain ⟨hpp, hlo, hhi⟩ := mem_primesIcc.1 hp
    exact mem_Icc.2 ⟨hpp.one_lt.le, hhi⟩
  rw [← sum_subset hsub]
  · refine sum_congr rfl fun p hp => ?_
    have hpr := fun i =>
      mem_primesIcc.1 (Fintype.mem_piFinset.1 hp i) |>.1
    unfold cutPsi primeWeight
    split_ifs with h
    · simp [*]
    · push Not at h
      obtain ⟨i, hi⟩ := h
      have h0 : ∏ i, (if (p i).Prime ∧ x ^ γ < p i then (1 : ℝ) else 0) = 0 :=
        prod_eq_zero (mem_univ i) <| by
          simp only [not_lt.2 hi, and_false, ↓reduceIte]
      rw [h0, mul_zero]
  · intro m hm hmp
    rw [mul_eq_zero]
    right
    rw [Fintype.mem_piFinset] at hmp
    push Not at hmp
    obtain ⟨i, hi⟩ := hmp
    refine prod_eq_zero (mem_univ i) ?_
    unfold primeWeight
    refine ite_eq_right_iff.2 fun h => ?_
    obtain ⟨hp, hlt⟩ := h
    exfalso
    apply hi
    exact mem_primesIcc.2 ⟨hp, Nat.ceil_le.2 hlt.le, mem_Icc.1 (Fintype.mem_piFinset.1 hm i) |>.2⟩

/-- The proxy sum as a tuple sum. -/
theorem proxySum_eq :
    proxySum q cw K CN x γ κ j Φ u v B =
      ∑ m ∈ Fintype.piFinset fun _ : Fin j => Icc 1 ⌊κ * x + 1⌋₊,
        cutPsi Φ (endpoint q cw K CN x u v B) x (∏ i, m i) * ∏ i, strippedProxy x γ j (m i) := by
  rfl

end

/-- Telescoping a difference of tuple sums. -/
theorem sum_sub_sum_eq_steps (S : Finset ℕ) (Ψ A B : ℕ → ℝ) (r : ℕ) :
    ∑ m ∈ Fintype.piFinset fun _ : Fin <| r + 1 => S, Ψ (∏ i, m i) * ∏ i, A (m i) -
      ∑ m ∈ Fintype.piFinset fun _ : Fin <| r + 1 => S, Ψ (∏ i, m i) * ∏ i, B (m i) =
      ∑ i : Fin (r + 1), ∑ m₀ ∈ S, ∑ m' ∈ Fintype.piFinset fun _ : Fin r => S,
        Ψ (m₀ * ∏ k, m' k) * (A m₀ - B m₀) *
          ∏ k, (if i.succAbove k < i then B else A) (m' k) := by
  rw [← sum_prod_sub_prod_eq, ← sum_sub_distrib]
  ring

end

/-!
# The endpoint bounds at one scale

The explicit size `𝒩 = (2/(1-q))^{K N'} S_B` of the remainders, with
`S_B = (2T²⁰/c + 1)³ + (T + E₂ + 1)³` bounding `|f_𝔟 - C_𝔟|` on `[1, x²]`, and the bound
`|P (f_𝔟 - C_𝔟)| ≤ 2^{K N'} (2/(1-q))^K 𝒩` on `[1, x²]`.
-/

section
open Finset

/-- The bound `S_B` for the centred slot statistic on `[1, x²]`. -/
noncomputable def slotBound (c E₂ x : ℝ) : ℝ :=
  (2 * logLog x ^ 20 / c + 1) ^ 3 + (logLog x + E₂ + 1) ^ 3

section
variable (q : ℝ) (K : ℕ) (CN c E₂ x : ℝ)

/-- The bound `𝒩` for the remainders. -/
noncomputable def normBound : ℝ :=
  (2 / (1 - q)) ^ (K * inertPerCluster K CN x) * slotBound c E₂ x

/-- The bound for the endpoint `P (f_𝔟 - C_𝔟)`. -/
noncomputable def endBound : ℝ :=
  2 ^ (K * inertPerCluster K CN x) * (2 / (1 - q)) ^ K * normBound q K CN c E₂ x

end

section
variable {c E₂ x : ℝ}

theorem slotBound_pos (hc : 0 < c) (hE₂ : 0 ≤ E₂) (hT : 0 ≤ logLog x) :
    1 ≤ slotBound c E₂ x := by
  unfold slotBound
  have h1 : 1 ≤ (2 * logLog x ^ 20 / c + 1) ^ 3 := one_le_pow₀ <| by
    have : 0 ≤ 2 * logLog x ^ 20 / c := by positivity
    linarith
  have h2 : 0 ≤ (logLog x + E₂ + 1) ^ 3 := by positivity
  linarith

/-- `|f_𝔟(h) - C_𝔟| ≤ S_B` on `[1, x²]`. -/
theorem abs_slot_sub_le (hx : 2 ≤ x) (hc : 0 < c) (hT : 0 < logLog x)
    (hE₂ : ∀ y : ℝ, 2 ≤ y → ∑ p ∈ primesIoc 1 y, (1 : ℝ) / p ≤ logLog y + E₂) (hE₂0 : 0 ≤ E₂)
    {k : ℕ} (hk : k ≤ 2) {u v : Fin (k + 1) → ℝ} {B : (Fin k → ℕ) → ℝ}
    (hadm : AdmissibleSlots c x u v) (hB : ∀ Q, 0 ≤ B Q ∧ B Q ≤ 1) {h : ℕ} (h1 : 1 ≤ h)
    (hh : (h : ℝ) ≤ x ^ 2) : |slotCount x u v B h - slotMean x u v B| ≤ slotBound c E₂ x := by
  have hf0 := slotCount_nonneg (x := x) u v (fun Q => hB Q |>.1) h
  have hC0 := slotMean_nonneg (x := x) u v fun Q => hB Q |>.1
  have hx1 : (1 : ℝ) < x := by linarith
  have hf := slotCount_le hx1 hc hT u v hB hadm.1 h1 hh
  have hu := fun i => lt_of_lt_of_le (by positivity) <| hadm.1 i
  have hv : ∑ i, v i ≤ 1 := by
    have := hadm.2
    have : 0 ≤ c / logLog x ^ 20 := by positivity
    linarith
  have hC := slotMean_le hx1 u v hB hu hv
  have hsum := hE₂ x hx
  have hk3 : k + 1 ≤ 3 := by omega
  have hb1 : (2 * logLog x ^ 20 / c) ^ (k + 1) ≤ (2 * logLog x ^ 20 / c + 1) ^ 3 := by
    have h0 : 0 ≤ 2 * logLog x ^ 20 / c := by positivity
    calc _ ≤ _ :=
          pow_le_pow_left₀ h0 (by linarith) _
      _ ≤ (2 * logLog x ^ 20 / c + 1) ^ 3 := pow_le_pow_right₀ (by linarith) hk3
  have hb2 : (∑ p ∈ primesIoc 1 x, (1 : ℝ) / p) ^ (k + 1) ≤ (logLog x + E₂ + 1) ^ 3 := le_trans (pow_le_pow_left₀ (sum_nonneg fun _ _ => by positivity) (by linarith) _)
      <| pow_le_pow_right₀ (by linarith) hk3
  unfold slotBound
  rw [abs_le]
  constructor <;> linarith

end

/-- The endpoint data at `x`. -/
theorem endpointData_of {q cw : ℝ} (hq : 0 < q) (hq₁ : q < 1) (hcw : 0 ≤ cw) (hcw₁ : cw ≤ 1)
    {K : ℕ} (hK : 1 ≤ K) {CN c E₂ x : ℝ} (hc : 0 < c) (hx : 2 ≤ x) (hL : 1 < Real.log x)
    (hT : 0 < logLog x)
    (hlay : 2 * ((inertPerCluster K CN x : ℝ) + 1) * K ≤ 4 / 100 * logLog x)
    (hV : ∀ a : ℝ, 1 / 10 ≤ a → 1 / 2 ≤ harmonicMass (band x a))
    (hsmall : Real.exp (2 * Real.log x ^ᵣ (19 / 100)) ≤ x ^ (c / logLog x ^ 20))
    (hE₂ : ∀ y : ℝ, 2 ≤ y → ∑ p ∈ primesIoc 1 y, (1 : ℝ) / p ≤ logLog y + E₂) (hE₂0 : 0 ≤ E₂)
    {k : ℕ} (hk : k ≤ 2) {u v : Fin (k + 1) → ℝ} {B : (Fin k → ℕ) → ℝ}
    (hadm : AdmissibleSlots c x u v) (hB : ∀ Q, 0 ≤ B Q ∧ B Q ≤ 1) :
    EndpointData q cw K CN x u v B <| normBound q K CN c E₂ x where
  one_le_K := hK
  q_pos := hq
  log_gt := hL
  logLog_pos := hT
  layout := hlay
  small a ha p hp i := by
    have h1 :=
      Real.rpow_le_rpow_of_exponent_le hL.le ha
    refine band_le hp |>.trans ?_
    exact le_trans (Real.exp_le_exp.2 <| by linarith) <| le_trans hsmall <| Real.rpow_le_rpow_of_exponent_le (by linarith) <| hadm.1 i
  norm_pos := by
    unfold normBound
    have h1 := slotBound_pos (E₂ := E₂) (x := x) hc hE₂0 hT.le
    positivity
  rest_le S hS h h1 hh := by
    refine abs_monoRest_le hq hq₁ hcw hcw₁ u v B hS (fun c' i hi =>
      hV _ <| by linarith [(inertExponent_mem hK hT hlay c'.isLt hi).1]) h |>.trans ?_
    unfold normBound
    exact mul_le_mul_of_nonneg_left (abs_slot_sub_le hx hc hT hE₂ hE₂0 hk hadm hB h1 hh) <| by positivity

/-- `|P (f_𝔟 - C_𝔟)| ≤ 2^{K N'} (2/(1-q))^K 𝒩` on `[1, x²]`. -/
theorem abs_endpoint_le {q cw : ℝ} (hq₁ : q < 1) {K : ℕ} {CN c E₂ x : ℝ} {k : ℕ}
    {u v : Fin (k + 1) → ℝ} {B : (Fin k → ℕ) → ℝ}
    (hE : EndpointData q cw K CN x u v B <| normBound q K CN c E₂ x)
    (hV : ∀ a : ℝ, 1 / 10 ≤ a → 1 / 2 ≤ harmonicMass (band x a)) {h : ℕ} (h1 : 1 ≤ h)
    (hh : (h : ℝ) ≤ x ^ 2) :
    |endpoint q cw K CN x u v B h| ≤ endBound q K CN c E₂ x := by
  have hq := hE.q_pos
  rw [endpoint_eq_sum q cw hq.ne' K CN x u v B]
  have hW : ∀ S ∈ clusterSets K <| inertPerCluster K CN x,
      |markedWeight Finset.univ q (fun i => band x <| distExponent K x S i) h| ≤
        (2 / (1 - q)) ^ K := by
    intro S hS
    rw [markedWeight_eq_prod hq.ne', abs_prod,
      show (2 / (1 - q)) ^ K = ∏ _i : Fin K, 2 / (1 - q) by
      rw [prod_const, card_univ, Fintype.card_fin]]
    refine prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i _ => ?_
    have hwin := inertExponent_mem hE.one_le_K hE.logLog_pos hE.layout i.isLt <| mem_range.1 <| mem_clusterSets.1 hS i |>.2 <| distIndex_mem (mem_clusterSets.1 hS i).1
    have hVi := hV (distExponent K x S i) <| by unfold distExponent; linarith [hwin.1]
    rw [abs_of_nonneg <| bandWeight_nonneg hq _ _ _]
    refine bandWeight_le hq hq₁ _ _ _ (by linarith) |>.trans ?_
    rw [div_le_div_iff₀ (by nlinarith) <| by linarith]
    nlinarith
  calc _ ≤ ∑ _S ∈ clusterSets K <| inertPerCluster K CN x,
          (2 / (1 - q)) ^ K * normBound q K CN c E₂ x :=
      le_trans (abs_sum_le_sum_abs _ _) <| by
        refine sum_le_sum fun S hS => ?_
        rw [abs_mul]
        exact mul_le_mul (hW S hS) (hE.rest_le S hS h h1 hh) (abs_nonneg _) <| by
          positivity
    _ ≤ 2 ^ (K * inertPerCluster K CN x) * ((2 / (1 - q)) ^ K * normBound q K CN c E₂ x) := by
        rw [sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (card_clusterSets_le _ _) <| by
          have := hE.norm_pos
          positivity
    _ = _ := by unfold endBound; ring

end

/-!
# The bound at one scale

At a fixed large `x`, `|Comp_j - Prox_j| ≤ j B₄ + j B₅`, with the explicit E4 bound `B₄` of
`abs_single_step_le` and E5 bound `B₅` of `abs_strip_step_le`, the factor sums bounded by
`Q_ρ = ρ ∑_{x^γ < p ≤ M} 1/p + ∏_{Y < p ≤ M} (1 - ρ/p)⁻¹`.
-/

open Finset

/-- `∑_{x^γ < p ≤ M} 1/p`. -/
noncomputable def recipSum (x γ : ℝ) (N : ℕ) : ℝ := ∑ p ∈ primesIoc (x ^ γ) N, (1 : ℝ) / p

/-- `∏_{Y < p ≤ M} (1 - ρ/p)⁻¹`. -/
noncomputable def highProd (x : ℝ) (N : ℕ) (ρ : ℝ) : ℝ :=
  ∏ p ∈ primesIoc (proxyCutoff x) N, (1 - ρ / p)⁻¹

theorem recipSum_nonneg (x γ : ℝ) (N : ℕ) : 0 ≤ recipSum x γ N :=
  sum_nonneg fun _ _ => by positivity

theorem highProd_nonneg {x : ℝ} {N : ℕ} {ρ : ℝ} (hρ : ρ < proxyCutoff x) :
    0 ≤ highProd x N ρ :=
  prod_nonneg fun p hp => by
    have := mem_primesIoc.1 hp |>.2.1
    have hY : 0 < proxyCutoff x := Real.exp_pos _
    rw [inv_nonneg, sub_nonneg, div_le_one <| by linarith]; linarith

section Factor
variable {x γ : ℝ} {j N : ℕ}

/-- The facts used to bound one factor of a companion. -/
structure ScaleFacts (x γ : ℝ) (j N : ℕ) : Prop where
  one_lt : 1 < x
  log_ge : 1 ≤ Real.log x
  gamma_pos : 0 < γ
  one_le_j : 1 ≤ j
  prodY : 1 ≤ (∏ p ∈ primesIcc 2 <| proxyCutoff x, (1 - (1 : ℝ) / p)) * (γ * Real.log x)
  cutoff_gt : Real.exp (Real.log x ^ᵣ (45 / 100)) < proxyCutoff x
  cutoff_le_rpow : proxyCutoff x ≤ x ^ γ
  cutoff_le_N : proxyCutoff x ≤ N
  exp_le_rpow : Real.exp (Real.log x ^ᵣ (28 / 100)) ≤ x ^ γ
  exp_le_cutoff : Real.exp (Real.log x ^ᵣ (28 / 100)) ≤ proxyCutoff x
  j_lt_cutoff : (j : ℝ) < proxyCutoff x

/-- The weight family of an E4 step. -/
noncomputable def stepWeight4 (x γ : ℝ) (j : ℕ) {r : ℕ} (i : Fin <| r + 1) (k : Fin r) : ℕ → ℝ :=
  if i.succAbove k < i then unstrippedProxy x γ j else primeWeight x γ

/-- The weight family of an E5 step. -/
noncomputable def stepWeight5 (x γ : ℝ) (j : ℕ) {r : ℕ} (i : Fin <| r + 1) (k : Fin r) : ℕ → ℝ :=
  if i.succAbove k < i then strippedProxy x γ j else unstrippedProxy x γ j

section
variable (h : ScaleFacts x γ j N) {r : ℕ}
include h

section
variable (hrj : r + 1 = j) (i : Fin <| r + 1) (k : Fin r)

theorem factorWeight_step4 :
    FactorWeight x γ j <| stepWeight4 x γ j i k := by
  unfold stepWeight4
  split_ifs
  · exact factorWeight_unstripped h.one_lt h.log_ge h.gamma_pos h.one_le_j h.prodY
      h.exp_le_cutoff
  · exact factorWeight_prime h.log_ge h.cutoff_gt h.cutoff_le_rpow h.exp_le_rpow

include hrj in
/-- One factor sum against `g r^Ω / m`. -/
theorem sum_step4_sq_le :
    ∑ m ∈ Icc 1 N, stepWeight4 x γ j i k m * cmul (fun p => proxyLoc x j p * r / p) m ≤
      r * recipSum x γ N + highProd x N r := by
  have hrY : (r : ℝ) < proxyCutoff x := by
    have : (r : ℝ) ≤ j := by exact_mod_cast (show r ≤ j by omega)
    linarith [h.j_lt_cutoff]
  have hrj' : (r : ℝ) ≤ j := by exact_mod_cast (show r ≤ j by omega)
  unfold stepWeight4
  split_ifs
  · exact sum_unstrippedProxy_sq_le h.one_lt h.log_ge h.gamma_pos h.one_le_j h.prodY
      h.cutoff_gt h.cutoff_le_N (Nat.cast_nonneg r) hrj' hrY |>.trans
      <| le_add_of_nonneg_left <| mul_nonneg (Nat.cast_nonneg r) <| recipSum_nonneg x γ N
  · exact sum_primeWeight_le h.log_ge h.cutoff_gt h.cutoff_le_rpow N (Nat.cast_nonneg r) |>.trans
      <| le_add_of_nonneg_right <| highProd_nonneg hrY

end

/-- One factor sum against `1/m`. -/
theorem sum_step4_div_le (i : Fin <| r + 1) (k : Fin r) :
    ∑ m ∈ Icc 1 N, stepWeight4 x γ j i k m * cmul (fun p => (p : ℝ)⁻¹) m ≤
      recipSum x γ N + highProd x N 1 := by
  have h1Y : (1 : ℝ) < proxyCutoff x := by
    have : (1 : ℝ) ≤ j := by exact_mod_cast h.one_le_j
    linarith [h.j_lt_cutoff]
  unfold stepWeight4
  split_ifs
  · exact sum_unstrippedProxy_div_le h.one_lt h.log_ge h.gamma_pos h.one_le_j h.prodY
      h.cutoff_gt h.cutoff_le_N |>.trans <| le_add_of_nonneg_left <| recipSum_nonneg x γ N
  · exact sum_primeWeight_div_le N |>.trans <| le_add_of_nonneg_right <| highProd_nonneg h1Y

end

/-- A product of factor sums. -/
theorem prod_le_pow {r : ℕ} (f : Fin r → ℝ) (hf0 : ∀ k, 0 ≤ f k) {Q : ℝ} (hf : ∀ k, f k ≤ Q) :
    ∏ k, f k ≤ Q ^ r := by
  rw [show Q ^ r = ∏ _k : Fin r, Q by simp]
  exact prod_le_prod₀ (fun k _ => hf0 k) fun k _ => hf k

end Factor

/-! ### The bound at one scale -/

section
variable (q : ℝ) (K : ℕ)

/-- The E4 bound for one step, with `R = j - 1` companion factors. -/
noncomputable def bound4 (CN c E₂ κ CΦ C₂ : ℝ) (M : ℕ → ℝ) (x γ δ : ℝ)
    (A R : ℕ) : ℝ :=
  M 0 * endBound q K CN c E₂ x * (⌊κ * x + 1⌋₊ / Real.log x ^ᵣ 3) *
      (R * recipSum x γ ⌊κ * x + 1⌋₊ + highProd x ⌊κ * x + 1⌋₊ R) ^ R +
    (A : ℝ) ^ 2 * (M 0 * (2 ^ (K * inertPerCluster K CN x) * normBound q K CN c E₂ x *
      (C₂ * (κ * x) * Real.log x ^ᵣ (-12)))) +
    M 1 * logLog x ^ (CΦ * 1) * ((3 * δ * (κ * x + 1) + 1) / x) * endBound q K CN c E₂ x *
      (4 * (κ * x + 1)) * (recipSum x γ ⌊κ * x + 1⌋₊ + highProd x ⌊κ * x + 1⌋₊ 1) ^ R

/-- The E5 bound for one step, with `r + 1 = j - 1` companion factors. -/
noncomputable def bound5 (CN c E₂ κ : ℝ) (M : ℕ → ℝ) (x γ cW SP c₃ : ℝ)
    (K' r : ℕ) : ℝ :=
  M 0 * endBound q K CN c E₂ x * cW * ⌊κ * x + 1⌋₊ * highProd x ⌊κ * x + 1⌋₊ 1 ^ r *
    (2 * cW * K' + 2 * SP * highProd x ⌊κ * x + 1⌋₊ 1 * (Real.log (proxyCutoff x) / c₃) /
      (γ ^ 2 * Real.log x ^ᵣ (19 / 10)))

end

variable {q cw : ℝ} (hq₁ : q < 1) {K : ℕ}
include hq₁

/-- E4 at one scale: `|Comp_j - Prox_j^0| ≤ j B₄`. -/
theorem abs_comp_sub_prox0_le {CN c Ch Cj κ CΦ C₂ x E₂ δ : ℝ}
    {M : ℕ → ℝ} {Φ : ℝ → ℝ} {k : ℕ} {u v : Fin (k + 1) → ℝ} {B : (Fin k → ℕ) → ℝ}
    (hE : EndpointData q cw K CN x u v B <| normBound q K CN c E₂ x)
    (hV : ∀ a : ℝ, 1 / 10 ≤ a → 1 / 2 ≤ harmonicMass (band x a))
    (hbox : BoxBound q K c Ch Cj κ C₂ x) (hC₂ : 0 ≤ C₂) (hΦ : IsCutoff κ CΦ M x Φ)
    (hκ : 1 < κ) (hxκ : κ ≤ x) (hsq : 4 * (κ * x + 1) ≤ x ^ 2) {R : ℕ} (hR : 1 ≤ R)
    (hsf : ScaleFacts x (presieveExponent c Ch x) (R + 1) ⌊κ * x + 1⌋₊)
    (hj2 : ((R + 1 : ℕ) : ℝ) ≤ Cj * logLogLog x + 1) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) {A : ℕ}
    (hA : (⌊κ * x + 1⌋₊ : ℝ) ≤ gridPt x (presieveExponent c Ch x) δ A) :
    |∑ m ∈ Fintype.piFinset fun _ : Fin <| R + 1 => Icc 1 ⌊κ * x + 1⌋₊,
        cutPsi Φ (endpoint q cw K CN x u v B) x (∏ i, m i) *
          ∏ i, primeWeight x (presieveExponent c Ch x) (m i) -
      ∑ m ∈ Fintype.piFinset fun _ : Fin <| R + 1 => Icc 1 ⌊κ * x + 1⌋₊,
        cutPsi Φ (endpoint q cw K CN x u v B) x (∏ i, m i) *
          ∏ i, unstrippedProxy x (presieveExponent c Ch x) (R + 1) (m i)| ≤
      (R + 1) * bound4 q K CN c E₂ κ CΦ C₂ M x (presieveExponent c Ch x) δ A R := by
  set γ := presieveExponent c Ch x
  set N := ⌊κ * x + 1⌋₊
  have hx := hsf.one_lt
  have hxγ := Real.one_le_rpow hx.le hsf.gamma_pos.le
  have hSE0 : 0 ≤ endBound q K CN c E₂ x := by
    have := hE.norm_pos
    unfold endBound
    have : 0 < 1 - q := by linarith
    positivity
  have ha01 := unstrippedProxy_le_one hx hsf.log_ge hsf.gamma_pos hsf.one_le_j
    hsf.prodY (j := R + 1)
  have hα : ∀ m, |primeProxyDiff x γ (R + 1) m| ≤ 1 := by
    intro m
    obtain ⟨h0, h1⟩ := ha01 m
    unfold primeProxyDiff
    split_ifs <;> rw [abs_le] <;> constructor <;> linarith
  have hαs : ∀ m : ℕ, (m : ℝ) ≤ x ^ γ → primeProxyDiff x γ (R + 1) m = 0 := by
    intro m hm
    unfold primeProxyDiff
    rw [proxies_eq_zero (j := R + 1) hx hsf.gamma_pos.le hm |>.1, sub_zero]
    exact ite_eq_right fun h => absurd h.2 <| not_lt.2 hm
  rw [sum_sub_sum_eq_steps]
  refine abs_sum_le_sum_abs _ _ |>.trans ?_
  rw [show ((R : ℝ) + 1) * bound4 q K CN c E₂ κ CΦ C₂ M x γ δ A R =
    ∑ _i : Fin (R + 1), bound4 q K CN c E₂ κ CΦ C₂ M x γ δ A R by
      simp]
  refine sum_le_sum fun i _ => ?_
  have hstep := abs_single_step_le hE hbox hC₂ hΦ hκ hx hxκ hxγ hsq hSE0 (fun h h1 hh => abs_endpoint_le hq₁ hE hV h1 hh) hδ0 hδ1 hA
    hsf.one_le_j hj2 hα hαs hR (stepWeight4 x γ (R + 1) i) <| factorWeight_step4 hsf i
  have hprod2 := prod_le_pow _ (fun k => sum_nonneg fun m _ => mul_nonneg
      (factorWeight_step4 hsf i k |>.nonneg m) <| cmul_nonneg (fun p _ => by
        have := proxyLoc_nonneg x (R + 1) p; positivity) m)
    <| sum_step4_sq_le hsf rfl i
  have hprod1 := prod_le_pow _ (fun k => sum_nonneg fun m _ => mul_nonneg
      (factorWeight_step4 hsf i k |>.nonneg m) <| cmul_nonneg (fun p _ => by positivity) m)
    <| sum_step4_div_le hsf i
  refine le_trans (le_of_eq ?_) <| hstep.trans ?_
  · rfl
  unfold bound4
  have hM0 := abs_nonneg _ |>.trans <| by simpa using hΦ.2.2.2 0 0
  have hτ : 0 ≤ M 1 * logLog x ^ (CΦ * 1) * ((3 * δ * (κ * x + 1) + 1) / x) := by
    have := cutoff_deriv_bound_nonneg hΦ 1
    push_cast at this
    have : 0 ≤ κ * x := by positivity
    positivity
  have hL0 : 0 ≤ Real.log x := by linarith [hsf.log_ge]
  have hcard := card_clusterSets_le K <| inertPerCluster K CN x
  have hNb := hE.norm_pos
  have hLr : 0 ≤ Real.log x ^ᵣ (-12) := Real.rpow_nonneg hL0 _
  gcongr

/-- E5 at one scale: `|Prox_j^0 - Prox_j| ≤ j B₅`. -/
theorem abs_prox0_sub_prox_le {CN c Ch κ CΦ x E₂ : ℝ}
    {M : ℕ → ℝ} {Φ : ℝ → ℝ} {k : ℕ} {u v : Fin (k + 1) → ℝ} {B : (Fin k → ℕ) → ℝ}
    (hE : EndpointData q cw K CN x u v B <| normBound q K CN c E₂ x)
    (hV : ∀ a : ℝ, 1 / 10 ≤ a → 1 / 2 ≤ harmonicMass (band x a)) (hΦ : IsCutoff κ CΦ M x Φ)
    (hκ : 1 < κ) (hxκ : κ ≤ x) (hκx : κ * x ≤ x ^ 2) {r : ℕ}
    (hsf : ScaleFacts x (presieveExponent c Ch x) (r + 2) ⌊κ * x + 1⌋₊)
    (hγ1 : presieveExponent c Ch x ≤ 1) {c₃ cW SP : ℝ} {K' : ℕ} (hc₃ : 0 < c₃)
    (hlogY : 0 < Real.log (proxyCutoff x))
    (hPiY : c₃ / Real.log (proxyCutoff x) ≤ ∏ p ∈ primesIcc 2 <| proxyCutoff x, (1 - (1 : ℝ) / p))
    (hcW : 0 ≤ cW)
    (hcount : ∀ w : ℝ, 0 ≤ w → ∑ m ∈ Icc 1 ⌊κ * x + 1⌋₊,
      (if (m : ℝ) ≤ w then proxyEnv x (presieveExponent c Ch x) (r + 2) m else 0) ≤ cW * w)
    (hSP : ∑ p ∈ candidatePrimes x, Real.log p / p ≤ SP)
    (hK' : Real.exp (Real.log x ^ᵣ (9 / 10)) ≤ 2 ^ K') :
    |∑ m ∈ Fintype.piFinset fun _ : Fin <| r + 2 => Icc 1 ⌊κ * x + 1⌋₊,
        cutPsi Φ (endpoint q cw K CN x u v B) x (∏ i, m i) *
          ∏ i, unstrippedProxy x (presieveExponent c Ch x) (r + 2) (m i) -
      ∑ m ∈ Fintype.piFinset fun _ : Fin <| r + 2 => Icc 1 ⌊κ * x + 1⌋₊,
        cutPsi Φ (endpoint q cw K CN x u v B) x (∏ i, m i) *
          ∏ i, strippedProxy x (presieveExponent c Ch x) (r + 2) (m i)| ≤
      (r + 2) * bound5 q K CN c E₂ κ M x (presieveExponent c Ch x) cW SP c₃ K' r := by
  set γ := presieveExponent c Ch x
  set N := ⌊κ * x + 1⌋₊
  have hx := hsf.one_lt
  have hx0 : 0 < x := by linarith
  have hκ0 : 0 < κ := by linarith
  have hSE0 : 0 ≤ endBound q K CN c E₂ x := by
    have := hE.norm_pos
    unfold endBound
    have : 0 < 1 - q := by linarith
    positivity
  have hΨ0 : ∀ h, N < h → cutPsi Φ (endpoint q cw K CN x u v B) x h = 0 :=
    fun h hh => cutPsi_eq_zero hΦ hx0 hκ0 hh
  have hΨ := abs_cutPsi_le (E := endpoint q cw K CN x u v B) hΦ hx0 hκ0 hκx hxκ hSE0 fun h h1 hh => abs_endpoint_le hq₁ hE hV h1 hh
  have hδ := sum_abs_delta_le (N := N) (j := r + 2) hx hsf.log_ge hsf.gamma_pos hγ1
    hsf.one_le_j hsf.cutoff_gt hsf.cutoff_le_N hc₃ hlogY hPiY hcount hSP hK'
  rw [sum_sub_sum_eq_steps]
  refine abs_sum_le_sum_abs _ _ |>.trans ?_
  rw [show ((r : ℝ) + 2) * bound5 q K CN c E₂ κ M x γ cW SP c₃ K' r =
    ∑ _i : Fin (r + 1 + 1), bound5 q K CN c E₂ κ M x γ cW SP c₃ K' r by
      rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring]
  refine sum_le_sum fun i _ => ?_
  have hU0 : ∀ k m, 0 ≤ stepWeight5 x γ (r + 2) i k m := by
    intro k m
    unfold stepWeight5
    split_ifs
    · exact strippedProxy_le hx hsf.log_ge hsf.gamma_pos hsf.one_le_j m |>.1
    · exact unstrippedProxy_le hx hsf.log_ge hsf.gamma_pos hsf.one_le_j m |>.1
  have hstep := abs_strip_step_le hsf.log_ge hsf.gamma_pos hsf.one_le_j hsf.prodY
    hsf.cutoff_gt hsf.cutoff_le_N _ hΨ0 hΨ hcW hcount (stepWeight5 x γ (r + 2) i) hU0 (by
      intro k m
      by_cases h : i.succAbove k < i
      · simp only [stepWeight5, h, ↓reduceIte]
        exact strippedProxy_le hx hsf.log_ge hsf.gamma_pos hsf.one_le_j m |>.2
      · simp only [stepWeight5, h, ↓reduceIte]
        exact unstrippedProxy_le hx hsf.log_ge hsf.gamma_pos hsf.one_le_j m |>.2)
  refine le_trans (le_of_eq ?_) <| hstep.trans ?_
  · rfl
  unfold bound5 highProd
  have hM0 := abs_nonneg _ |>.trans <| by simpa using hΦ.2.2.2 0 0
  have hP1 : 0 ≤ ∏ p ∈ primesIoc (proxyCutoff x) N, (1 - (1 : ℝ) / p)⁻¹ :=
    highProd_nonneg <| by
      have := hsf.j_lt_cutoff
      have : (1 : ℝ) ≤ ((r + 2 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ r + 2 by omega)
      linarith
  exact mul_le_mul_of_nonneg_left hδ <| by positivity

end Erdos408.TypeII
