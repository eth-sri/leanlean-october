module

public import Erdos408.Extraction.TypeII.Final

/-!
# E4–E5 at large `x`

The pointwise facts at one large scale, and the assembly of `|Comp_j - Prox_j|`.
-/

public section

namespace Erdos408.TypeII

open Finset Filter

/-- The scale facts at a large `x`. -/
theorem scaleFacts_of {c Ch κ c₃ : ℝ} {x } {j : ℕ} (hc₃ : 0 < c₃)
    (hmert : ∀ y, 2 ≤ y → c₃ / Real.log y ≤ ∏ p ∈ primesIcc 2 y, (1 - (1 : ℝ) / p))
    (hκ : 1 < κ) (hx : 2 ≤ x) (hL : 16 ≤ Real.log x) (hT : 50 ≤ logLog x)
    (hγ : logLog x ^ (-21 : ℝ) ≤ presieveExponent c Ch x)
    (h21 : logLog x ^ (21 : ℝ) ≤ Real.log x ^ (72 / 100 : ℝ))
    (h25 : logLog x ^ (25 : ℝ) ≤ Real.log x ^ (1 / 2 : ℝ))
    (hTc : 1 / c₃ ≤ logLog x ^ 4)
    (hj : 1 ≤ j) (hjY : 2 * j + 4 ≤ Real.log x ^ (1 / 2 : ℝ)) :
    ScaleFacts x (presieveExponent c Ch x) j ⌊κ * x + 1⌋₊ := by
  set γ := presieveExponent c Ch x
  set L := Real.log x
  set T := logLog x
  have hL0 : 0 < L := by linarith
  have hT0 : 0 < T := by linarith
  have hx0 : 0 < x := by linarith
  have hexpγ := exp_le_rpow_gamma hx0 hL0 hT0 hγ h21
  have hexpY := exp_le_proxyCutoff hL0 hT0 (h25.trans (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)))
  have hT25 : T ^ 25 = T ^ (25 : ℝ) := by norm_cast
  have hlogY : Real.log (proxyCutoff x) = L / T ^ 25 := by unfold proxyCutoff; rw [Real.log_exp]
  -- `L / T^{25} ≥ L^{1/2}`
  have hYL : L ^ (1 / 2 : ℝ) ≤ L / T ^ 25 := by
    rw [le_div_iff₀ (by positivity), hT25]
    calc L ^ (1 / 2 : ℝ) * T ^ (25 : ℝ) ≤ L ^ (1 / 2 : ℝ) * L ^ (1 / 2 : ℝ) := by gcongr
      _ = L := by rw [← Real.rpow_add hL0]; norm_num
  have hY2 : 2 ≤ proxyCutoff x := by
    have h1 : (1 : ℝ) ≤ L ^ (28 / 100 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
    have := Real.add_one_le_exp (L ^ (28 / 100 : ℝ))
    linarith
  refine ⟨by linarith, by linarith, lt_of_lt_of_le (by positivity) hγ, hj, one_le_prod_mul hc₃ hmert (by linarith) hT0 hγ hY2 hTc, ?_, ?_, ?_, hexpγ, hexpY, ?_⟩
  · -- `exp(L^{0.45}) < Y`
    unfold proxyCutoff
    rw [Real.exp_lt_exp]
    have h1 : L ^ (45 / 100 : ℝ) < L ^ (1 / 2 : ℝ) :=
      Real.rpow_lt_rpow_of_exponent_lt (by linarith) (by norm_num)
    grind
  · -- `Y ≤ x^γ`
    have hγT : 1 ≤ γ * T ^ (25 : ℕ) := by
      have h1 := mul_le_mul_of_nonneg_right hγ (show 0 ≤ T ^ (25 : ℕ) by positivity)
      have h2 : T ^ (-21 : ℝ) * T ^ (25 : ℕ) = T ^ (4 : ℕ) := by
        rw [hT25, ← Real.rpow_add hT0]; norm_num
      have h3 : (1 : ℝ) ≤ T ^ (4 : ℕ) := one_le_pow₀ (by linarith)
      linarith
    unfold proxyCutoff
    rw [Real.rpow_def_of_pos hx0, Real.exp_le_exp, div_le_iff₀ (pow_pos hT0 25)]
    have := mul_le_mul_of_nonneg_left hγT hL0.le
    linarith
  · -- `Y ≤ M`
    have h1 : proxyCutoff x ≤ x := by
      calc _ = _ := rfl
        _ ≤ _ := Real.exp_le_exp.2 (by
            rw [div_le_iff₀ (pow_pos hT0 25)]
            have : 1 ≤ T ^ 25 := one_le_pow₀ (by linarith)
            nlinarith)
        _ = x := Real.exp_log hx0
    have h2 : x ≤ ⌊κ * x + 1⌋₊ := by
      have := Nat.lt_floor_add_one (κ * x + 1)
      nlinarith
    linarith
  · -- `j < Y`
    have h2 : L / T ^ 25 ≤ proxyCutoff x := by
      unfold proxyCutoff
      have := Real.add_one_le_exp (L / T ^ 25)
      linarith
    linarith

/-- The factor sums at a large `x`: with `u = L^{1/200}`, the powers of the factor sums are
at most `u` for every number `R ≤ C_j s + 1` of companion factors. -/
theorem factor_sums_le {EM2 c Ch κ b } {x } (hb : 0 ≤ b)
    (hEM2 : ∀ y z, 2 ≤ y → y ≤ z →
      |∑ p ∈ primesIoc y z, (1 : ℝ) / p - Real.log (Real.log z / Real.log y)| ≤ EM2 / Real.log y)
    (hκ : 1 < κ) (hx : 2 ≤ x) (hL : 1 ≤ Real.log x) (hT : 1 ≤ logLog x)
    (hs : 0 ≤ logLogLog x) (hN2 : ⌊κ * x + 1⌋₊ ≤ x ^ 2)
    (hsf : ScaleFacts x (presieveExponent c Ch x) 1 ⌊κ * x + 1⌋₊)
    (hγ : logLog x ^ (-21 : ℝ) ≤ presieveExponent c Ch x)
    (hγ1 : presieveExponent c Ch x ≤ 1) (hγ2 : 2 ≤ x ^ presieveExponent c Ch x)
    (hEγ : EM2 ≤ Real.log (x ^ presieveExponent c Ch x))
    (hEY : EM2 ≤ Real.log (proxyCutoff x))
    (hlogY : Real.log (proxyCutoff x) = Real.log x / logLog x ^ 25)
    (hRY : 2 * (b * (logLogLog x + 1)) ≤ proxyCutoff x)
    (hexp : Real.exp ((2 * b + 216 * b ^ 2) * (logLogLog x ^ 3 + 1)) ≤ Real.log x ^ (1 / 200 : ℝ))
    {R : ℕ} (hR : (R : ℝ) ≤ b * (logLogLog x + 1)) (hR1 : 1 ≤ R) :
    (R * recipSum x (presieveExponent c Ch x) ⌊κ * x + 1⌋₊ +
        highProd x ⌊κ * x + 1⌋₊ R) ^ R ≤ Real.log x ^ (1 / 200 : ℝ) ∧
      (recipSum x (presieveExponent c Ch x) ⌊κ * x + 1⌋₊ + highProd x ⌊κ * x + 1⌋₊ 1) ^ R ≤
        Real.log x ^ (1 / 200 : ℝ) ∧
      highProd x ⌊κ * x + 1⌋₊ 1 ^ (R - 1) ≤ Real.log x ^ (1 / 200 : ℝ) ∧
      highProd x ⌊κ * x + 1⌋₊ 1 ≤ Real.log x ^ (1 / 200 : ℝ) := by
  set γ := presieveExponent c Ch x
  set N := ⌊κ * x + 1⌋₊
  set s := logLogLog x
  set T := logLog x
  set L := Real.log x
  have hL0 : 0 < L := by linarith
  have hT0 : 0 < T := by linarith
  have hγ0 : 0 < γ := hsf.gamma_pos
  have hxγN : x ^ γ ≤ N := by
    have h1 : x ^ γ ≤ x := by
      calc x ^ γ ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) hγ1
        _ = x := Real.rpow_one x
    have h2 : x ≤ (N : ℝ) := by
      have := Nat.lt_floor_add_one (κ * x + 1)
      nlinarith
    linarith
  have hlogN : Real.log N ≤ 2 * L := by
    have hN0 : (0 : ℝ) < N := by linarith
    calc _ ≤ Real.log (x ^ 2) := Real.log_le_log hN0 hN2
      _ = _ := by rw [Real.log_pow]; push_cast; ring
  -- `∑_{x^γ < p ≤ M} 1/p ≤ log 2 + 21 s + 1`
  have hrec : recipSum x γ N ≤ Real.log 2 + 21 * s + 1 := by
    refine (show recipSum x γ N ≤ Real.log (Real.log N / Real.log (x ^ γ)) + 1 by
        have h := hEM2 _ _ hγ2 hxγN
        rw [abs_le] at h
        unfold recipSum
        linarith [(div_le_one (Real.log_pos (by linarith))).2 hEγ]).trans ?_
    have hlg : Real.log (x ^ γ) = γ * L := Real.log_rpow (show 0 < x by linarith) γ
    have hq : Real.log N / Real.log (x ^ γ) ≤ 2 * T ^ (21 : ℝ) := by
      rw [hlg, div_le_iff₀ (by positivity)]
      have := mul_le_mul_of_nonneg_left hγ (show 0 ≤ 2 * T ^ (21 : ℝ) * L by positivity)
      have e : 2 * T ^ (21 : ℝ) * L * T ^ (-21 : ℝ) = 2 * L := by
        rw [mul_comm (2 * T ^ (21 : ℝ)) L, mul_assoc, mul_assoc, ← Real.rpow_add hT0]
        norm_num; ring
      nlinarith
    have hq0 : 0 < Real.log N / Real.log (x ^ γ) := by
      have h1 : 0 < Real.log N := Real.log_pos (by linarith)
      have h2 : 0 < Real.log (x ^ γ) := Real.log_pos (by linarith)
      positivity
    have := Real.log_le_log hq0 hq
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_rpow hT0] at this
    have hs' : Real.log T = s := rfl
    linarith
  -- `∏_{Y < p ≤ M} (1 - ρ/p)⁻¹ ≤ exp(2ρ(log 2 + 25 s + 1))`
  have hN1 : (1 : ℝ) < N := lt_of_lt_of_le (by
      have : (1 : ℝ) ≤ Real.exp (L ^ (45 / 100 : ℝ)) := Real.one_le_exp (by positivity)
      linarith [hsf.cutoff_gt]) hsf.cutoff_le_N
  have hhigh : ∀ ρ : ℝ, 0 ≤ ρ → 2 * ρ ≤ proxyCutoff x →
      highProd x N ρ ≤ Real.exp (2 * ρ * (Real.log 2 + 25 * s + 1)) := by
    intro ρ hρ hρY
    refine (show highProd x N ρ ≤ Real.exp (2 * ρ * (Real.log (Real.log N / Real.log (proxyCutoff x)) + 1)) by
        have h2 : 2 ≤ proxyCutoff x := (by
              have h1 : (1 : ℝ) ≤ L ^ (45 / 100 : ℝ) := Real.one_le_rpow hL (by norm_num)
              have := Real.add_one_le_exp (L ^ (45 / 100 : ℝ))
              linarith [hsf.cutoff_gt])
        have hN := hsf.cutoff_le_N
        unfold highProd
        refine (prod_inv_one_sub_le_exp (primesIoc (proxyCutoff x) N) (fun p => ρ / p)
          (fun p hp => div_nonneg hρ ((show ∀ p ∈ primesIoc (proxyCutoff x) N, (0 : ℝ) < p from fun p hp => by
                have := (mem_primesIoc.1 hp).2.1
                linarith) p hp).le) fun p hp => ?_).trans ?_
        · have := (mem_primesIoc.1 hp).2.1
          rw [div_le_iff₀ (by linarith)]; linarith
        · apply Real.exp_le_exp.2
          have h := hEM2 _ _ h2 hN
          rw [abs_le] at h
          have  := (div_le_one (Real.log_pos (by linarith))).2 hEY
          have hρs : ∑ i ∈ primesIoc (proxyCutoff x) N, ρ / i =
              ρ * ∑ i ∈ primesIoc (proxyCutoff x) N, (1 : ℝ) / i := by
            rw [mul_sum]; ring
          nlinarith).trans (Real.exp_le_exp.2 ?_)
    have hlY : 0 < Real.log (proxyCutoff x) := by rw [hlogY]; positivity
    have := Real.log_le_log (show 0 < Real.log N / Real.log (proxyCutoff x) by
        have h1 : 0 < Real.log N := Real.log_pos hN1
        positivity) (show Real.log N / Real.log (proxyCutoff x) ≤ 2 * T ^ 25 by
        rw [hlogY, div_le_iff₀ (by positivity)]
        field_simp
        linarith)
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at this
    have hs' : Real.log T = s := rfl
    push_cast at this
    nlinarith
  -- apply the power bound
  have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg R
  have hR1' : (1 : ℝ) ≤ R := by exact_mod_cast hR1
  have hrec0 := recipSum_nonneg x γ N
  have hl2 : 0 < Real.log 2 := by positivity
  have hrec' : recipSum x γ N ≤ Real.log 2 + 25 * s + 1 := by linarith
  have hYR : 2 * (R : ℝ) ≤ proxyCutoff x := by nlinarith
  have hY1' : 2 * (1 : ℝ) ≤ proxyCutoff x := by nlinarith
  have hhR := hhigh R hR0 hYR
  have hh1 := hhigh 1 zero_le_one hY1'
  have hmono : Real.exp (2 * 1 * (Real.log 2 + 25 * s + 1)) ≤
      Real.exp (2 * R * (Real.log 2 + 25 * s + 1)) := by
    apply Real.exp_le_exp.2
    have : 0 ≤ Real.log 2 + 25 * s + 1 := by positivity
    nlinarith
  have hhP0 : 0 ≤ highProd x N 1 := highProd_nonneg (by linarith)
  have hhPR0 : 0 ≤ highProd x N R := highProd_nonneg (by linarith)
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine (factor_pow_le hs hR0 hb hR hrec' (by positivity) ?_ R le_rfl).trans hexp
    linarith
  · refine (factor_pow_le hs hR0 hb hR hrec' (by positivity) ?_ R le_rfl).trans hexp
    have : recipSum x γ N ≤ R * recipSum x γ N := le_mul_of_one_le_left hrec0 hR1'
    linarith
  · refine (factor_pow_le hs hR0 hb hR (by positivity) hhP0 ?_ (R - 1)
      (by simp)).trans hexp
    linarith
  · have := (factor_pow_le hs hR0 hb hR (by positivity) hhP0 (by linarith) 1
      (by push_cast; linarith)).trans hexp
    grind

variable {q cw : ℝ} (hq₁ : q < 1) {K : ℕ} {CN c Ch : ℝ}
include hq₁

/-- E4 at a large `x`: `|Comp_j - Prox_j^0| ≤ C₄ x L^{-3} u⁴`. -/
theorem final_E4 {Cj κ CΦ C₂ x E₂ : ℝ}
    {M } {Φ } {k : ℕ} {u v } {B : (Fin k → ℕ) → ℝ}
    (hE : EndpointData q cw K CN x u v B (normBound q K CN c E₂ x))
    (hV : ∀ a, 1 / 10 ≤ a → 1 / 2 ≤ harmonicMass (band x a))
    (hbox : BoxBound q K c Ch Cj κ C₂ x) (hC₂ : 0 ≤ C₂) (hΦ : IsCutoff κ CΦ M x Φ)
    (hκ : 1 < κ) (hx4 : 4 * κ + 4 ≤ x) (hL : 1 ≤ Real.log x) (hT : 0 < logLog x)
    (hN2 : ⌊κ * x + 1⌋₊ + 1 ≤ x ^ 2)
    (hL3 : Real.log x ^ 3 ≤ κ * x) {r }
    (hsf : ScaleFacts x (presieveExponent c Ch x) (r + 2) ⌊κ * x + 1⌋₊)
    (hj2 : (r + 2 : ℕ) ≤ Cj * logLogLog x + 1)
    (hSE0 : 0 ≤ endBound q K CN c E₂ x)
    (hF1 : endBound q K CN c E₂ x ≤ Real.log x ^ (1 / 200 : ℝ))
    (hF3 : r + 2 ≤ Real.log x ^ (1 / 200 : ℝ))
    (hF4 : ((r + 1 : ℕ) * recipSum x (presieveExponent c Ch x) ⌊κ * x + 1⌋₊ +
      highProd x ⌊κ * x + 1⌋₊ (r + 1 : ℕ)) ^ (r + 1) ≤ Real.log x ^ (1 / 200 : ℝ))
    (hF5 : (recipSum x (presieveExponent c Ch x) ⌊κ * x + 1⌋₊ + highProd x ⌊κ * x + 1⌋₊ 1) ^
      (r + 1) ≤ Real.log x ^ (1 / 200 : ℝ))
    (hF6 : logLog x ^ (CΦ * 1) ≤ Real.log x ^ (1 / 200 : ℝ)) :
    |∑ m ∈ Fintype.piFinset (fun _ : Fin (r + 2) => Icc 1 ⌊κ * x + 1⌋₊),
        cutPsi Φ (endpoint q cw K CN x u v B) x (∏ i, m i) *
          ∏ i, primeWeight x (presieveExponent c Ch x) (m i) -
      ∑ m ∈ Fintype.piFinset (fun _ : Fin (r + 2) => Icc 1 ⌊κ * x + 1⌋₊),
        cutPsi Φ (endpoint q cw K CN x u v B) x (∏ i, m i) *
          ∏ i, unstrippedProxy x (presieveExponent c Ch x) (r + 2) (m i)| ≤
      (2 * κ * M 0 + 25 * M 0 * C₂ * κ + 56 * κ ^ 2 * M 1) * x * Real.log x ^ (-3 : ℝ) *
        (Real.log x ^ (1 / 200 : ℝ)) ^ 4 := by
  set γ := presieveExponent c Ch x
  set N := ⌊κ * x + 1⌋₊
  set L := Real.log x
  have hx0 : 0 < x := by linarith
  have hκx1 : 1 ≤ κ * x := by nlinarith
  set δ := L ^ (-3 : ℝ) with hδ
  have hδ0 : 0 < δ := by positivity
  have hδinv : δ = (L ^ (3 : ℕ))⁻¹ := by rw [hδ, Real.rpow_neg (show 0 < L by linarith).le, show L ^ (3 : ℝ) = L ^ 3 by simp]
  have hδ1 : δ ≤ 1 := by
    rw [hδinv]; exact inv_le_one_of_one_le₀ (one_le_pow₀ hL)
  set A := ⌈2 * Real.log (N + 1) / δ⌉₊ with hAdef
  have hA := gridPt_ge (Real.one_le_rpow hsf.one_lt.le hsf.gamma_pos.le) hδ0 hδ1 N
  have hAle : A ≤ 5 * L ^ 4 := by
    have h1 : A < 2 * Real.log (N + 1) / δ + 1 := Nat.ceil_lt_add_one
      (div_nonneg (mul_nonneg (by norm_num) (Real.log_nonneg (by
        simp))) hδ0.le)
    have h2 : Real.log (N + 1) ≤ 2 * L := by
      calc _ ≤ _ := Real.log_le_log (by positivity) hN2
        _ = _ := by rw [Real.log_pow]; push_cast; ring
    have h3 : 2 * Real.log (N + 1) / δ ≤ 4 * L ^ 4 := by
      rw [hδinv, div_inv_eq_mul]
      calc _ ≤ 2 * (2 * L) * L ^ 3 := by gcongr
        _ = 4 * L ^ 4 := by ring
    have h4 : 1 ≤ L ^ 4 := one_le_pow₀ hL
    linarith
  have hE4 := abs_comp_sub_prox0_le hq₁ hE hV hbox hC₂ hΦ hκ (by linarith) (by nlinarith) (R := r + 1) (by omega)
    hsf hj2 hδ0.le hδ1 hA
  have hb4 := bound4_le (A := A) hsf.one_lt hκ hL (by grind) ((abs_nonneg _).trans (by simpa using hΦ.2.2.2 0 0)) (by
      have h := cutoff_deriv_bound_nonneg hΦ 1
      push_cast at h
      exact nonneg_of_mul_nonneg_left h (by positivity)) hC₂ hSE0 hF1 (by
      refine le_trans ?_ hF1
      unfold endBound
      have h3 := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ (2 / (1 - q)) ^ K from one_le_pow₀ (by
            rw [le_div_iff₀ (by linarith)]; linarith [hE.q_pos])) (mul_pos (show (0 : ℝ) < 2 ^ (K * inertPerCluster K CN x) by positivity) hE.norm_pos).le
      grind) hE.norm_pos.le
    hF3 hF4 (by
      have := recipSum_nonneg x γ N
      have : 0 ≤ highProd x N (r + 1 : ℕ) := highProd_nonneg (by
        have := hsf.j_lt_cutoff
        grind)
      positivity) hF5 (by
      have := recipSum_nonneg x γ N
      have : 0 ≤ highProd x N 1 := highProd_nonneg (by
        have := hsf.j_lt_cutoff
        grind)
      positivity) hF6 (by
          have := Nat.floor_le (show 0 ≤ κ * x + 1 by positivity)
          linarith) hAle (by
          rw [div_le_iff₀ hx0]
          have hδx : 1 ≤ κ * x * δ := by
            rwa [hδinv, ← div_eq_mul_inv, le_div_iff₀ (by positivity), one_mul]
          grind) (by linarith)
  grind

/-- E5 at a large `x`: `|Prox_j^0 - Prox_j| ≤ C₅ x L^{-1} L^{-1/10} u⁶`. -/
theorem final_E5 {κ CΦ x E₂ : ℝ}
    {M } {Φ } {k : ℕ} {u v } {B : (Fin k → ℕ) → ℝ}
    (hE : EndpointData q cw K CN x u v B (normBound q K CN c E₂ x))
    (hV : ∀ a, 1 / 10 ≤ a → 1 / 2 ≤ harmonicMass (band x a)) (hΦ : IsCutoff κ CΦ M x Φ)
    (hκ : 1 < κ) (hx4 : 4 * κ + 4 ≤ x) (hL : 1 ≤ Real.log x) (hT : 1 ≤ logLog x) {r }
    (hsf : ScaleFacts x (presieveExponent c Ch x) (r + 2) ⌊κ * x + 1⌋₊)
    (hγ : logLog x ^ (-21 : ℝ) ≤ presieveExponent c Ch x) (hγ1 : presieveExponent c Ch x ≤ 1)
    {c₃ CW EM1 } (hc₃ : 0 < c₃) (hCW : 0 ≤ CW)
    (hPiY : c₃ / Real.log (proxyCutoff x) ≤ ∏ p ∈ primesIcc 2 (proxyCutoff x), (1 - (1 : ℝ) / p))
    (hcount : ∀ w : ℝ, 0 ≤ w → ∑ m ∈ Icc 1 ⌊κ * x + 1⌋₊,
      (if m ≤ w then proxyEnv x (presieveExponent c Ch x) (r + 2) m else 0) ≤
        CW / (presieveExponent c Ch x * Real.log x) * w)
    (hSP : ∑ p ∈ candidatePrimes x, Real.log p / p ≤ Real.log x ^ (45 / 100 : ℝ) + EM1)
    (hEM1 : EM1 ≤ Real.log x ^ (45 / 100 : ℝ)) (hEM10 : 0 ≤ EM1)
    (hSE0 : 0 ≤ endBound q K CN c E₂ x)
    (hF1 : endBound q K CN c E₂ x ≤ Real.log x ^ (1 / 200 : ℝ))
    (hF3 : r + 2 ≤ Real.log x ^ (1 / 200 : ℝ))
    (hPr : highProd x ⌊κ * x + 1⌋₊ 1 ^ r ≤ Real.log x ^ (1 / 200 : ℝ))
    (hP1 : highProd x ⌊κ * x + 1⌋₊ 1 ≤ Real.log x ^ (1 / 200 : ℝ))
    (hT42 : logLog x ^ (42 : ℝ) ≤ Real.log x ^ (1 / 200 : ℝ)) :
    |∑ m ∈ Fintype.piFinset (fun _ : Fin (r + 2) => Icc 1 ⌊κ * x + 1⌋₊),
        cutPsi Φ (endpoint q cw K CN x u v B) x (∏ i, m i) *
          ∏ i, unstrippedProxy x (presieveExponent c Ch x) (r + 2) (m i) -
      ∑ m ∈ Fintype.piFinset (fun _ : Fin (r + 2) => Icc 1 ⌊κ * x + 1⌋₊),
        cutPsi Φ (endpoint q cw K CN x u v B) x (∏ i, m i) *
          ∏ i, strippedProxy x (presieveExponent c Ch x) (r + 2) (m i)| ≤
      2 * κ * M 0 * CW * (6 * CW + 4 / c₃) * x * Real.log x ^ (-1 : ℝ) *
        Real.log x ^ (-(1 / 10) : ℝ) * (Real.log x ^ (1 / 200 : ℝ)) ^ 6 := by
  set γ := presieveExponent c Ch x
  set N := ⌊κ * x + 1⌋₊
  set L := Real.log x
  set T := logLog x
  have hT0 : 0 < T := by linarith
  have hx0 : 0 < x := by linarith
  have hγ0 := hsf.gamma_pos
  have hlogY : Real.log (proxyCutoff x) = L / T ^ 25 := by unfold proxyCutoff; rw [Real.log_exp]
  have hlogY0 : 0 < Real.log (proxyCutoff x) := by rw [hlogY]; positivity
  set K' := ⌈L ^ (9 / 10 : ℝ) / Real.log 2⌉₊ with hK'def
  have hl2 : 0 < Real.log 2 := by positivity
  have hcW0 : 0 ≤ CW / (γ * L) := by positivity
  have hE5 := abs_prox0_sub_prox_le hq₁ hE hV hΦ hκ (by linarith) (by nlinarith) hsf hγ1 hc₃ hlogY0 hPiY hcW0 hcount
    hSP (by
        rw [← show Real.exp (K' * Real.log 2) = 2 ^ K' by rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]]
        apply Real.exp_le_exp.2
        have := Nat.le_ceil (L ^ (9 / 10 : ℝ) / Real.log 2)
        rw [div_le_iff₀ hl2] at this
        linarith)
  have hγinv : 1 / γ ≤ T ^ (21 : ℝ) := by
    rw [div_le_iff₀ hγ0]
    have e : T ^ (21 : ℝ) * T ^ (-21 : ℝ) = 1 := by rw [← Real.rpow_add hT0]; norm_num
    linarith [mul_le_mul_of_nonneg_left hγ (show 0 ≤ T ^ (21 : ℝ) by positivity)]
  have hT2142 : T ^ (21 : ℝ) ≤ T ^ (42 : ℝ) := Real.rpow_le_rpow_of_exponent_le hT (by norm_num)
  have hb5 := bound5_le (q := q) (K := K) (CN := CN) (c := c) (E₂ := E₂) (κ := κ) (M := M)
    (x := x) (γ := γ) (cW := CW / (γ * L)) (SP := L ^ (45 / 100) + EM1) (c₃ := c₃)
    (CW := CW) (K' := K') (r := r) hsf.one_lt hκ hL (by grind) ((abs_nonneg _).trans (by simpa using hΦ.2.2.2 0 0)) hc₃ hCW hγ0 hSE0 hF1 hF3 hcW0 (by
        calc _ = CW / L * (1 / γ) := by field_simp
          _ ≤ _ := mul_le_mul_of_nonneg_left (show 1 / γ ≤ L ^ (1 / 200 : ℝ) by grind) (by positivity)
          _ = CW * L ^ (1 / 200 : ℝ) / L := by ring) (by
        have := Nat.floor_le (show 0 ≤ κ * x + 1 by positivity)
        have : 1 ≤ κ * x := by nlinarith
        linarith)
    (highProd_nonneg (by
          have := hsf.j_lt_cutoff
          grind)) hPr hP1 (by
              have h1 : (K' : ℝ) < L ^ (9 / 10 : ℝ) / Real.log 2 + 1 := Nat.ceil_lt_add_one (by positivity)
              have h2 : L ^ (9 / 10 : ℝ) / Real.log 2 ≤ 2 * L ^ (9 / 10 : ℝ) := by
                rw [div_le_iff₀ hl2]
                have := Real.log_two_gt_d9
                nlinarith [Real.rpow_nonneg (show 0 < L by linarith).le (9 / 10 : ℝ)]
              have h3 : 1 ≤ L ^ (9 / 10 : ℝ) := Real.one_le_rpow hL (by norm_num)
              linarith) (by positivity) (show L ^ (45 / 100 : ℝ) + EM1 ≤ 2 * L ^ (45 / 100 : ℝ) by linarith) hlogY0.le (by
              rw [hlogY, div_le_iff₀ (by positivity)]
              have : 1 ≤ T ^ 25 := one_le_pow₀ hT
              nlinarith) (show 1 / γ ^ 2 ≤ L ^ (1 / 200) by
        refine le_trans ?_ hT42
        rw [show 1 / γ ^ 2 = (1 / γ) ^ 2 by simp]
        calc _ ≤ _ := pow_le_pow_left₀ (by positivity) hγinv 2
          _ = _ := by rw [← Real.rpow_natCast, ← Real.rpow_mul hT0.le]; norm_num)
  grind
