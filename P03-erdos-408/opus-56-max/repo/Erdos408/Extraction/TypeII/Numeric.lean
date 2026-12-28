module

public import Erdos408.Extraction.TypeII.Pointwise

/-!
# The size of the bounds

Every factor of `B₄` and `B₅` other than the powers of `L` is `exp(O(s³)) = L^{o(1)}`:

* `∑_{x^γ < p ≤ M} 1/p ≤ log(2/γ) + 1` and `∏_{Y < p ≤ M} (1 - ρ/p)⁻¹ ≤ exp(2ρ(log(2T²⁵) + 1))`
  by Mertens' second theorem, so the factor-sum powers are `exp(O(R² s))`;
* `𝒩, 2^{K N'}` and the endpoint bound are `exp(O(s))`, and `T^{C_Φ} = exp(C_Φ s)`.
-/

public section

namespace Erdos408.TypeII

open Finset Filter

/-! ### Polynomial bookkeeping in `s` -/

/-- The factor-sum powers: `(R ρ + exp(2R(log 2 + 25 s + 1)))^R ≤ exp(A(s³ + 1))`. -/
theorem factor_pow_le {s R b ρ } (hs : 0 ≤ s) (hR : 0 ≤ R) (hb : 0 ≤ b)
    (hRb : R ≤ b * (s + 1)) (hρs : ρ ≤ Real.log 2 + 25 * s + 1) {Q }
    (hQ0 : 0 ≤ Q) (hQ : Q ≤ R * ρ + Real.exp (2 * R * (Real.log 2 + 25 * s + 1))) (n : ℕ)
    (hn : (n : ℝ) ≤ R) :
    Q ^ n ≤ Real.exp ((2 * b + 216 * b ^ 2) * (s ^ 3 + 1)) := by
  have hl2 : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
  have hl20 : 0 < Real.log 2 := by positivity
  set u := 2 * R * (Real.log 2 + 25 * s + 1) with hu
  have hu0 : 0 ≤ u := by positivity
  have h1 : R * ρ ≤ Real.exp u := by
    calc _ ≤ u := by
          nlinarith
      _ ≤ _ := by linarith [Real.add_one_le_exp u]
  have hQ' : Q ≤ Real.exp (1 + u) := by
    rw [Real.exp_add]
    have : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
    nlinarith
  refine (show Q ^ n ≤ Real.exp (n * (1 + u)) by
      rw [Real.exp_nat_mul]
      gcongr).trans (Real.exp_le_exp.2 ?_)
  have hnu : n * (1 + u) ≤ R * (1 + u) := by gcongr
  have : R * (1 + u) ≤ R + 2 * R ^ 2 * (25 * s + 2) := by
    rw [hu]; nlinarith
  linarith [show R + 2 * R ^ 2 * (25 * s + 2) ≤ (2 * b + 216 * b ^ 2) * (s ^ 3 + 1) by
      obtain ⟨h1, h2, -⟩ := show s + 1 ≤ 2 * (s ^ 3 + 1) ∧ (s + 1) ^ 3 ≤ 4 * (s ^ 3 + 1) ∧ s ^ 2 + 1 ≤ 2 * (s ^ 3 + 1) by
          refine ⟨?_, ?_, ?_⟩
          · nlinarith [sq_nonneg (s - 1), sq_nonneg s]
          · nlinarith [mul_nonneg hs (sq_nonneg (s - 1))]
          · nlinarith [mul_nonneg hs (sq_nonneg (s - 1))]
      have hR2 : R ^ 2 ≤ b ^ 2 * (s + 1) ^ 2 := by
        nlinarith
      have h3 : (s + 1) ^ 2 * (25 * s + 2) ≤ 27 * (s + 1) ^ 3 := by nlinarith
      have hA : R ≤ 2 * b * (s ^ 3 + 1) := by nlinarith
      have hB : 2 * R ^ 2 * (25 * s + 2) ≤ 216 * b ^ 2 * (s ^ 3 + 1) := by
        calc _ ≤ 2 * (b ^ 2 * (s + 1) ^ 2) * (25 * s + 2) := by gcongr
          _ = 2 * b ^ 2 * ((s + 1) ^ 2 * (25 * s + 2)) := by ring
          _ ≤ 2 * b ^ 2 * (27 * (s + 1) ^ 3) := by gcongr
          _ ≤ 2 * b ^ 2 * (27 * (4 * (s ^ 3 + 1))) := by gcongr
          _ = 216 * b ^ 2 * (s ^ 3 + 1) := by ring
      linarith]

/-! ### The endpoint bounds are `L^{o(1)}` -/

/-- `N' ≤ |C_N| s + 1`. -/
theorem inertPerCluster_le {K } (hK : 1 ≤ K) {CN x } (hs : 0 ≤ logLogLog x) :
    inertPerCluster K CN x ≤ |CN| * logLogLog x + 1 := by
  unfold inertPerCluster
  have hK' : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have h1 : CN * logLogLog x / K ≤ |CN| * logLogLog x := by
    rw [div_le_iff₀ (by linarith)]
    have : CN * logLogLog x ≤ |CN| * logLogLog x :=
      mul_le_mul_of_nonneg_right (le_abs_self _) hs
    have : |CN| * logLogLog x ≤ |CN| * logLogLog x * K :=
      le_mul_of_one_le_right (by positivity) hK'
    linarith
  have h2 := Nat.ceil_lt_add_one (show 0 ≤ |CN| * logLogLog x by positivity)
  have h3 : ⌈CN * logLogLog x / K⌉₊ ≤ ⌈|CN| * logLogLog x⌉₊ := Nat.ceil_mono h1
  have h4 : (⌈CN * logLogLog x / K⌉₊ : ℝ) ≤ ⌈|CN| * logLogLog x⌉₊ := by exact_mod_cast h3
  linarith

/-- The endpoint bound is at most `exp(A (s² + 1))`. -/
theorem endBound_le_exp {q } (hq : 0 < q) (hq₁ : q < 1) {K } (hK : 1 ≤ K)
    {CN c E₂ } (hc : 0 < c) (hE₂ : 0 ≤ E₂) {x } (hT : 1 ≤ logLog x)
    (hs : 0 ≤ logLogLog x) :
    endBound q K CN c E₂ x ≤ Real.exp ((K * (Real.log 2 + Real.log (2 / (1 - q))) *
      (|CN| + 2) + 60 + |Real.log ((2 / c + 1) ^ 3 + (E₂ + 2) ^ 3)|) *
        (logLogLog x ^ 2 + 1)) := by
  set s := logLogLog x
  set T := logLog x
  have hT0 : 0 < T := by linarith
  set Cs := (2 / c + 1) ^ 3 + (E₂ + 2) ^ 3 with hCs
  have hc2 : 0 ≤ 2 / c := by positivity
  have hCs1 : 1 ≤ Cs := by
    have : 1 ≤ (2 / c + 1) ^ 3 := one_le_pow₀ (by linarith)
    have : 0 ≤ (E₂ + 2) ^ 3 := by positivity
    linarith
  have hSB := show slotBound c E₂ x ≤ ((2 / c + 1) ^ 3 + (E₂ + 2) ^ 3) * logLog x ^ 60 by
      unfold slotBound
      set T := logLog x
      have hT20 : 1 ≤ T ^ 20 := one_le_pow₀ hT
      have h1 : 2 * T ^ 20 / c + 1 ≤ (2 / c + 1) * T ^ 20 := by
        grind
      have h2 : T + E₂ + 1 ≤ (E₂ + 2) * T ^ 20 := by
        have : T ≤ T ^ 20 := le_self_pow₀ hT (by norm_num)
        nlinarith
      have h1' : (2 * T ^ 20 / c + 1) ^ 3 ≤ ((2 / c + 1) * T ^ 20) ^ 3 :=
        by gcongr
      have h2' : (T + E₂ + 1) ^ 3 ≤ ((E₂ + 2) * T ^ 20) ^ 3 :=
        by gcongr
      grind
  have hexp := show 2 ^ (K * inertPerCluster K CN x) * ((2 / (1 - q)) ^ K * (2 / (1 - q)) ^ (K * inertPerCluster K CN x)) ≤ Real.exp (K * (Real.log 2 + Real.log (2 / (1 - q))) * (|CN| * logLogLog x + 2)) by
      have hb : 1 ≤ 2 / (1 - q) := by rw [le_div_iff₀ (by linarith)]; linarith
      have hb0 : 0 < 2 / (1 - q) := by linarith
      have hlb : 0 ≤ Real.log (2 / (1 - q)) := Real.log_nonneg hb
      have hl2 : 0 ≤ Real.log 2 := by positivity
      have hN' := inertPerCluster_le (CN := CN) hK hs
      set N' := inertPerCluster K CN x
      rw [← pow_add, ← Real.rpow_natCast, ← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num),
        Real.rpow_def_of_pos hb0, ← Real.exp_add]
      apply Real.exp_le_exp.2
      push_cast
      have h1 := mul_le_mul_of_nonneg_left hN' (show 0 ≤ (K : ℝ) * Real.log 2 by positivity)
      have h2 := mul_le_mul_of_nonneg_left (show (N' : ℝ) + 1 ≤ |CN| * logLogLog x + 2 by linarith)
        (show 0 ≤ (K : ℝ) * Real.log (2 / (1 - q)) by positivity)
      nlinarith
  have hpos : 0 ≤ slotBound c E₂ x := (zero_le_one).trans (slotBound_pos hc hE₂ hT0.le)
  refine (show endBound q K CN c E₂ x ≤ Real.exp (K * (Real.log 2 + Real.log (2 / (1 - q))) * (|CN| * s + 2)) * (Real.exp (Real.log Cs) * Real.exp (60 * s)) by
      unfold endBound normBound
      rw [Real.exp_log (by linarith), ← show T ^ 60 = Real.exp (60 * s) by
          have : T = Real.exp s := (exp_logLogLog hT0).symm
          rw [this, ← Real.exp_nat_mul]
          norm_num]
      calc _
          = _ := by ring
        _ ≤ _ := mul_le_mul hexp hSB hpos (by positivity)).trans ?_
  rw [← Real.exp_add, ← Real.exp_add]
  apply Real.exp_le_exp.2
  have hs2 : s ≤ s ^ 2 + 1 := by nlinarith
  set l := K * (Real.log 2 + Real.log (2 / (1 - q))) with hl
  have hCN : 0 ≤ |CN| := abs_nonneg _
  have e3 : l * (|CN| * s + 2) ≤ l * ((|CN| + 2) * (s ^ 2 + 1)) :=
    mul_le_mul_of_nonneg_left (by nlinarith) (by
        have := Real.log_nonneg (show 1 ≤ 2 / (1 - q) by
            rw [le_div_iff₀ (by linarith)]
            linarith)
        positivity)
  have e5 : Real.log Cs ≤ |Real.log Cs| * (s ^ 2 + 1) :=
    (le_abs_self _).trans (le_mul_of_one_le_right (abs_nonneg _) (by nlinarith))
  grind

variable {x : ℝ}

/-! ### Pointwise inputs at one scale -/

/-- Candidate primes lie in `primesIoc 1 (exp(L^{0.45}))`. -/
theorem candidatePrimes_subset (hL : 1 ≤ Real.log x) :
    candidatePrimes x ⊆ primesIoc 1 (Real.exp (Real.log x ^ (45 / 100 : ℝ))) := fun p hp => by
  obtain ⟨hpp, -, hle⟩ := mem_candidatePrimes hL hp
  exact mem_primesIoc_one.2 ⟨hpp, hle⟩

/-- The grid reaches `M`: `M ≤ x^γ (1 + δ)^A` for `A = ⌈2 log(M + 1)/δ⌉`. -/
theorem gridPt_ge {γ δ } (hxγ : 1 ≤ x ^ γ) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (N : ℕ) :
    (N : ℝ) ≤ gridPt x γ δ ⌈2 * Real.log (N + 1) / δ⌉₊ := by
  unfold gridPt
  set A := ⌈2 * Real.log (N + 1) / δ⌉₊
  have hA : 2 * Real.log (N + 1) / δ ≤ A := Nat.le_ceil _
  have h1 : N + 1 ≤ (1 + δ) ^ A := by
    calc _ = _ := (Real.exp_log (by positivity)).symm
      _ ≤ Real.exp (A * (δ / 2)) := by
          apply Real.exp_le_exp.2
          rw [div_le_iff₀ hδ0] at hA
          nlinarith
      _ = Real.exp (δ / 2) ^ A := by rw [← Real.exp_nat_mul]
      _ ≤ _ := pow_le_pow_left₀ (by positivity) (show Real.exp (δ / 2) ≤ 1 + δ by
          have h := Real.abs_exp_sub_one_sub_id_le (show |δ / 2| ≤ 1 by
            grind)
          rw [abs_le] at h
          nlinarith) A
  nlinarith

/-- The `P`-numbers are rare: `w^θ ∏_P (1 - p^{-θ})⁻¹ ≤ (c₃ / log Y) w` for `w ≥ x^γ`, with
`θ = 1 - L^{-0.45}`, once `γ L^{0.55}` beats `2e ∑_P 1/p + log(log Y / c₃)`. -/
theorem rankin_small {γ c₃ S₀ : ℝ} (hx : 1 < x) (hL : 1 ≤ Real.log x)
    (hL28 : 2 ≤ Real.log x ^ (28 / 100 : ℝ))
    (hc₃ : 0 < c₃) (hlogY : 0 < Real.log (proxyCutoff x))
    (hS : ∑ p ∈ candidatePrimes x, (1 : ℝ) / p ≤ S₀)
    (hbig : 2 * Real.exp 1 * S₀ + Real.log (Real.log (proxyCutoff x) / c₃) ≤
      γ * Real.log x ^ (55 / 100 : ℝ))
    (w) (hw : x ^ γ ≤ w) :
    w ^ (1 - Real.log x ^ (-(45 / 100) : ℝ)) *
        ∏ p ∈ candidatePrimes x, (1 - (p : ℝ) ^ (-(1 - Real.log x ^ (-(45 / 100) : ℝ))))⁻¹ ≤
      c₃ / Real.log (proxyCutoff x) * w := by
  set η := Real.log x ^ (-(45 / 100) : ℝ) with hη
  have hL0 : 0 < Real.log x := by linarith
  have hη0 : 0 < η := by positivity
  have hη1 : η ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hL (by norm_num)
  have hxγ : 0 < x ^ γ := by positivity
  have hw0 : 0 < w := lt_of_lt_of_le hxγ hw
  -- `w^{1-η} ≤ w exp(-γ L^{0.55})`
  have hpθ : ∀ p ∈ candidatePrimes x, p ^ (-(1 - η)) ≤ Real.exp 1 * (1 / p) := by
    intro p hp
    obtain ⟨hpp, hlo, hle⟩ := mem_candidatePrimes hL hp
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hpp.pos
    rw [show -(1 - η) = η + -1 by ring, Real.rpow_add hp0, Real.rpow_neg_one, ← div_eq_mul_inv,
      mul_one_div]
    refine div_le_div_of_nonneg_right ?_ hp0.le
    rw [Real.rpow_def_of_pos hp0]
    apply Real.exp_le_exp.2
    calc _ ≤ _ :=
          mul_le_mul_of_nonneg_right (show Real.log p ≤ Real.log x ^ (45 / 100 : ℝ) by
              rw [← Real.log_exp (Real.log x ^ (45 / 100 : ℝ))]
              gcongr) hη0.le
      _ = 1 := by
          rw [hη, ← Real.rpow_add hL0]; norm_num
  have hhalf : ∀ p ∈ candidatePrimes x, (p : ℝ) ^ (-(1 - η)) ≤ 1 / 2 := by
    intro p hp
    obtain ⟨hpp, hlo, -⟩ := mem_candidatePrimes hL hp
    have hp6 : (6 : ℝ) ≤ p := by
      have h2 : (2.7 : ℝ) ≤ Real.exp 1 := by have := Real.exp_one_gt_d9; linarith
      have h3 : Real.exp 2 ≤ Real.exp (Real.log x ^ (28 / 100 : ℝ)) := Real.exp_le_exp.2 hL28
      have h4 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      nlinarith
    have := hpθ p hp
    have : Real.exp 1 * (1 / p) ≤ 1 / 2 := by
      have := Real.exp_one_lt_d9
      rw [mul_one_div, div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
    linarith
  calc _
      ≤ _ :=
        mul_le_mul (show w ^ (1 - η) ≤ w * Real.exp (-(γ * Real.log x ^ (55 / 100 : ℝ))) by
            rw [Real.rpow_sub hw0, Real.rpow_one, div_eq_mul_inv]
            refine mul_le_mul_of_nonneg_left ?_ hw0.le
            rw [← Real.rpow_neg hw0.le]
            calc _ ≤ _ := Real.rpow_le_rpow_of_nonpos hxγ hw (by linarith)
              _ = Real.exp (-(γ * Real.log x ^ (55 / 100 : ℝ))) := by
                  rw [← Real.rpow_mul (by linarith), Real.rpow_def_of_pos (by linarith)]
                  congr 1
                  have e : Real.log x * η = Real.log x ^ (55 / 100 : ℝ) := by
                    rw [hη, ← Real.rpow_one_add' hL0.le (by norm_num)]; norm_num
                  grind) (show ∏ p ∈ candidatePrimes x, (1 - (p : ℝ) ^ (-(1 - η)))⁻¹ ≤ Real.exp (2 * Real.exp 1 * S₀) by
            refine (prod_inv_one_sub_le_exp _ _ (fun p hp => by positivity) hhalf).trans ?_
            apply Real.exp_le_exp.2
            have : ∑ p ∈ candidatePrimes x, (p : ℝ) ^ (-(1 - η)) ≤ Real.exp 1 * S₀ := by
              rw [← mul_le_mul_iff_of_pos_left (show (0 : ℝ) < 1 by norm_num)]
              calc _
                  ≤ ∑ p ∈ candidatePrimes x, Real.exp 1 * (1 / p) := by
                    rw [one_mul]; exact sum_le_sum hpθ
                _ = Real.exp 1 * ∑ p ∈ candidatePrimes x, (1 : ℝ) / p := by rw [mul_sum]
                _ ≤ 1 * (Real.exp 1 * S₀) := by
                    rw [one_mul]; gcongr
            linarith) (prod_nonneg fun p hp => by have := hhalf p hp; rw [inv_nonneg]; linarith) (by positivity)
    _ = w * Real.exp (2 * Real.exp 1 * S₀ - γ * Real.log x ^ (55 / 100 : ℝ)) := by
        rw [mul_assoc, ← Real.exp_add]; ring_nf
    _ ≤ w * Real.exp (-Real.log (Real.log (proxyCutoff x) / c₃)) := by
        gcongr; linarith
    _ = _ := by
        rw [Real.exp_neg, Real.exp_log (by positivity), inv_div, mul_comm]
