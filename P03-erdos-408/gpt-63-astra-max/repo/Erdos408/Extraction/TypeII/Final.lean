module

public import Erdos408.Extraction.TypeII.Pointwise

/-!
# The size of the bounds

Every factor of `B₄` and `B₅` other than the powers of `L` is `exp(O(s³)) = L^{o(1)}`:

* `∑_{x^γ < p ≤ M} 1/p ≤ log(2/γ) + 1` and `∏_{Y < p ≤ M} (1 - ρ/p)⁻¹ ≤ exp(2ρ(log(2T²⁵) + 1))`
  by Mertens' second theorem, so the factor-sum powers are `exp(O(R² s))`;
* `𝒩, 2^{K N'}` and the endpoint bound are `exp(O(s))`, and `T^{C_Φ} = exp(C_Φ s)`.
-/

@[expose] public section

namespace Erdos408.TypeII

section
open Finset

/-- `∑_{x^γ < p ≤ M} 1/p ≤ log(log M / log x^γ) + 1`, by Mertens. -/
theorem recipSum_le {E x γ : ℝ} {N : ℕ}
    (hE : ∀ y z : ℝ, 2 ≤ y → y ≤ z →
      |∑ p ∈ primesIoc y z, (1 : ℝ) / p - Real.log (Real.log z / Real.log y)| ≤ E / Real.log y)
    (h2 : 2 ≤ x ^ γ) (hN : x ^ γ ≤ N) (hEγ : E ≤ Real.log (x ^ γ)) :
    recipSum x γ N ≤ Real.log (Real.log N / Real.log (x ^ γ)) + 1 := by
  have h := hE _ _ h2 hN
  rw [abs_le] at h
  have := div_le_one (Real.log_pos <| by linarith) |>.2 hEγ
  unfold recipSum
  linarith [h.2]

/-- `∏_{Y < p ≤ M} (1 - ρ/p)⁻¹ ≤ exp(2ρ (log(log M / log Y) + 1))`, by Mertens. -/
theorem highProd_le {E x : ℝ} {N : ℕ} {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hE : ∀ y z : ℝ, 2 ≤ y → y ≤ z →
      |∑ p ∈ primesIoc y z, (1 : ℝ) / p - Real.log (Real.log z / Real.log y)| ≤ E / Real.log y)
    (h2 : 2 ≤ proxyCutoff x) (hρY : 2 * ρ ≤ proxyCutoff x) (hN : proxyCutoff x ≤ N)
    (hEY : E ≤ Real.log (proxyCutoff x)) :
    highProd x N ρ ≤
      Real.exp (2 * ρ * (Real.log (Real.log N / Real.log (proxyCutoff x)) + 1)) := by
  unfold highProd
  have hpos : ∀ p ∈ primesIoc (proxyCutoff x) N, (0 : ℝ) < p := fun p hp => by
    have := (mem_primesIoc.1 hp).2.1
    linarith
  refine (prod_inv_one_sub_le_exp (primesIoc (proxyCutoff x) N) (fun p => ρ / (p : ℝ))
    (fun p hp => div_nonneg hρ (hpos p hp).le) fun p hp => ?_).trans ?_
  · have := (mem_primesIoc.1 hp).2.1
    rw [div_le_iff₀ <| by linarith]; linarith
  · apply Real.exp_le_exp.2
    have h := hE _ _ h2 hN
    rw [abs_le] at h
    have := (div_le_one (Real.log_pos <| by linarith)).2 hEY
    rw [show ∑ i ∈ primesIoc (proxyCutoff x) N, ρ / (i : ℝ) =
        ρ * ∑ i ∈ primesIoc (proxyCutoff x) N, (1 : ℝ) / i by
      rw [mul_sum]; exact sum_congr rfl fun i _ => by ring]
    nlinarith

/-! ### Polynomial bookkeeping in `s` -/

theorem cube_bounds {s : ℝ} (hs : 0 ≤ s) : s + 1 ≤ 2 * (s ^ 3 + 1) ∧
    (s + 1) ^ 3 ≤ 4 * (s ^ 3 + 1) ∧ s ^ 2 + 1 ≤ 2 * (s ^ 3 + 1) := by
  refine ⟨?_, ?_, ?_⟩
  · nlinarith [sq_nonneg (s - 1), sq_nonneg s]
  · nlinarith [sq_nonneg (s - 1), mul_nonneg hs (sq_nonneg <| s - 1)]
  · nlinarith [sq_nonneg (s - 1), mul_nonneg hs (sq_nonneg <| s - 1)]

/-- `R + 2R²(25s + 2) ≤ A (s³ + 1)` for `0 ≤ R ≤ b (s + 1)`. -/
theorem poly_le {s R b : ℝ} (hs : 0 ≤ s) (hR : 0 ≤ R) (hb : 0 ≤ b) (hRb : R ≤ b * (s + 1)) :
    R + 2 * R ^ 2 * (25 * s + 2) ≤ (2 * b + 216 * b ^ 2) * (s ^ 3 + 1) := by
  obtain ⟨h1, h2, -⟩ := cube_bounds hs
  have hR2 : R ^ 2 ≤ b ^ 2 * (s + 1) ^ 2 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ hR hRb 2
  nlinarith

/-- The factor-sum powers: `(R ρ + exp(2R(log 2 + 25 s + 1)))^R ≤ exp(A(s³ + 1))`. -/
theorem factor_pow_le {s R b ρ : ℝ} (hs : 0 ≤ s) (hR : 0 ≤ R) (hb : 0 ≤ b)
    (hRb : R ≤ b * (s + 1)) (hρs : ρ ≤ Real.log 2 + 25 * s + 1) {Q : ℝ}
    (hQ0 : 0 ≤ Q) (hQ : Q ≤ R * ρ + Real.exp (2 * R * (Real.log 2 + 25 * s + 1))) (n : ℕ)
    (hn : (n : ℝ) ≤ R) :
    Q ^ n ≤ Real.exp ((2 * b + 216 * b ^ 2) * (s ^ 3 + 1)) := by
  have hl2 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
  have hl20 : 0 < Real.log 2 := Real.log_pos <| by norm_num
  set u := 2 * R * (Real.log 2 + 25 * s + 1) with hu
  have hu0 : 0 ≤ u := by positivity
  have h1 : R * ρ ≤ Real.exp u := by
    calc R * ρ ≤ u := by
          rw [hu]; nlinarith
      _ ≤ Real.exp u := by linarith [Real.add_one_le_exp u]
  have hQ' : Q ≤ Real.exp (1 + u) := by
    rw [Real.exp_add]
    have : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    nlinarith [Real.exp_pos u]
  have hpow : Q ^ n ≤ Real.exp (n * (1 + u)) := by
    rw [Real.exp_nat_mul]  -- `exp (n * a) = exp a ^ n`
    exact pow_le_pow_left₀ hQ0 hQ' n
  refine hpow.trans <| Real.exp_le_exp.2 ?_
  have hnu : (n : ℝ) * (1 + u) ≤ R * (1 + u) := mul_le_mul_of_nonneg_right hn <| by linarith
  have : R * (1 + u) ≤ R + 2 * R ^ 2 * (25 * s + 2) := by
    rw [hu]; nlinarith
  linarith [poly_le hs hR hb hRb]

/-! ### The endpoint bounds are `L^{o(1)}` -/

/-- `N' ≤ |C_N| s + 1`. -/
theorem inertPerCluster_le {K : ℕ} (hK : 1 ≤ K) {CN x : ℝ} (hs : 0 ≤ logLogLog x) :
    (inertPerCluster K CN x : ℝ) ≤ |CN| * logLogLog x + 1 := by
  unfold inertPerCluster
  have hK' : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have h1 : CN * logLogLog x / K ≤ |CN| * logLogLog x := by
    rw [div_le_iff₀ <| by linarith]
    have : CN * logLogLog x ≤ |CN| * logLogLog x :=
      mul_le_mul_of_nonneg_right (le_abs_self _) hs
    have : |CN| * logLogLog x ≤ |CN| * logLogLog x * K :=
      le_mul_of_one_le_right (by positivity) hK'
    linarith
  have h2 := Nat.ceil_lt_add_one <| show 0 ≤ |CN| * logLogLog x by positivity
  have h4 : (⌈CN * logLogLog x / K⌉₊ : ℝ) ≤ ⌈|CN| * logLogLog x⌉₊ := by exact_mod_cast (Nat.ceil_mono h1)
  linarith

/-- `S_B ≤ C_s T^{60}` with `C_s = (2/c + 1)³ + (E₂ + 2)³`. -/
theorem slotBound_le_mul {c E₂ x : ℝ} (hc : 0 < c) (hE₂ : 0 ≤ E₂) (hT : 1 ≤ logLog x) :
    slotBound c E₂ x ≤ ((2 / c + 1) ^ 3 + (E₂ + 2) ^ 3) * logLog x ^ 60 := by
  unfold slotBound
  set T := logLog x
  have hT20 : 1 ≤ T ^ 20 := one_le_pow₀ hT
  have h1 : 2 * T ^ 20 / c + 1 ≤ (2 / c + 1) * T ^ 20 := by
    rw [show 2 * T ^ 20 / c = 2 / c * T ^ 20 by ring]; nlinarith
  have h2 : T + E₂ + 1 ≤ (E₂ + 2) * T ^ 20 := by
    have : T ≤ T ^ 20 := le_self_pow₀ hT <| by norm_num
    nlinarith
  have h1' :=
    pow_le_pow_left₀ (by positivity) h1 3
  have h2' :=
    pow_le_pow_left₀ (by positivity) h2 3
  have e1 : ((2 / c + 1) * T ^ 20) ^ 3 = (2 / c + 1) ^ 3 * T ^ 60 := by ring
  linarith

section
variable {q : ℝ} (hq : 0 < q) (hq₁ : q < 1) {K : ℕ} (hK : 1 ≤ K)
include hq hq₁ hK

/-- `2^{K N'} (2/(1-q))^{K(N' + 1)} ≤ exp(K (log 2 + log(2/(1-q))) (|C_N| s + 2))`. -/
theorem exp_factors_le {CN x : ℝ}
    (hs : 0 ≤ logLogLog x) :
    2 ^ (K * inertPerCluster K CN x) * ((2 / (1 - q)) ^ K *
        (2 / (1 - q)) ^ (K * inertPerCluster K CN x)) ≤
      Real.exp (K * (Real.log 2 + Real.log (2 / (1 - q))) * (|CN| * logLogLog x + 2)) := by
  have hb : 1 ≤ 2 / (1 - q) := by rw [le_div_iff₀ <| by linarith]; linarith
  have hb0 : 0 < 2 / (1 - q) := by linarith
  have hlb := Real.log_nonneg hb
  have hl2 : 0 ≤ Real.log 2 := Real.log_nonneg <| by norm_num
  have hN' := inertPerCluster_le (CN := CN) hK hs
  set N' := inertPerCluster K CN x
  rw [← pow_add, ← Real.rpow_natCast, ← Real.rpow_natCast, Real.rpow_def_of_pos <| by norm_num,
    Real.rpow_def_of_pos hb0, ← Real.exp_add]
  apply Real.exp_le_exp.2
  push_cast
  have h1 := mul_le_mul_of_nonneg_left hN' <| show 0 ≤ (K : ℝ) * Real.log 2 by positivity
  have hN2 : (N' : ℝ) + 1 ≤ |CN| * logLogLog x + 2 := by linarith
  have h2 := mul_le_mul_of_nonneg_left hN2
    <| show 0 ≤ (K : ℝ) * Real.log (2 / (1 - q)) by positivity
  have h3 : 0 ≤ (K : ℝ) * Real.log 2 := by positivity
  nlinarith

/-- The endpoint bound is at most `exp(A (s² + 1))`. -/
theorem endBound_le_exp
    {CN c E₂ : ℝ} (hc : 0 < c) (hE₂ : 0 ≤ E₂) {x : ℝ} (hT : 1 ≤ logLog x)
    (hs : 0 ≤ logLogLog x) :
    endBound q K CN c E₂ x ≤ Real.exp ((K * (Real.log 2 + Real.log (2 / (1 - q))) *
      (|CN| + 2) + 60 + |Real.log <| (2 / c + 1) ^ 3 + (E₂ + 2) ^ 3|) *
        (logLogLog x ^ 2 + 1)) := by
  set s := logLogLog x
  set T := logLog x
  have hT0 : 0 < T := by linarith
  set Cs := (2 / c + 1) ^ 3 + (E₂ + 2) ^ 3 with hCs
  have hc2 : 0 ≤ 2 / c := by positivity
  have hCs1 : 1 ≤ Cs := by
    have : 1 ≤ (2 / c + 1) ^ 3 := one_le_pow₀ <| by linarith
    have : 0 ≤ (E₂ + 2) ^ 3 := by positivity
    linarith
  have hT60 : T ^ 60 = Real.exp (60 * s) := by
    have : T = Real.exp s := exp_logLogLog hT0 |>.symm
    rw [this, ← Real.exp_nat_mul]; norm_num
  have hSB := slotBound_le_mul hc hE₂ hT
  have hexp := exp_factors_le hq hq₁ hK (CN := CN) hs
  have hend : endBound q K CN c E₂ x ≤
      Real.exp (K * (Real.log 2 + Real.log (2 / (1 - q))) * (|CN| * s + 2)) *
        (Real.exp (Real.log Cs) * Real.exp (60 * s)) := by
    unfold endBound normBound
    rw [Real.exp_log <| by linarith, ← hT60]
    exact le_of_eq_of_le (by ring)
      <| mul_le_mul hexp hSB ((zero_le_one).trans <| slotBound_pos hc hE₂ hT0.le) <| by positivity
  refine hend.trans ?_
  rw [← Real.exp_add, ← Real.exp_add]
  apply Real.exp_le_exp.2
  have hs2 : s ≤ s ^ 2 + 1 := by nlinarith [sq_nonneg (s - 1)]
  have hs1 : 1 ≤ s ^ 2 + 1 := by nlinarith
  set l := K * (Real.log 2 + Real.log (2 / (1 - q))) with hl
  have hb : 1 ≤ 2 / (1 - q) := by rw [le_div_iff₀ <| by linarith]; linarith
  have hKl : 0 ≤ l := by
    have := Real.log_nonneg hb
    have := Real.log_nonneg <| show (1 : ℝ) ≤ 2 by norm_num
    positivity
  have hCN : 0 ≤ |CN| := abs_nonneg _
  have e2 : |CN| * s + 2 ≤ (|CN| + 2) * (s ^ 2 + 1) := by nlinarith
  have e3 :=
    mul_le_mul_of_nonneg_left e2 hKl
  have e4 : 60 * s ≤ 60 * (s ^ 2 + 1) := by linarith
  have e5 : Real.log Cs ≤ |Real.log Cs| * (s ^ 2 + 1) :=
    le_abs_self _ |>.trans <| le_mul_of_one_le_right (abs_nonneg _) hs1
  have : (l * (|CN| + 2) + 60 + |Real.log Cs|) * (s ^ 2 + 1) =
      l * ((|CN| + 2) * (s ^ 2 + 1)) + 60 * (s ^ 2 + 1) + |Real.log Cs| * (s ^ 2 + 1) := by ring
  linarith

end

/-! ### Pointwise inputs at one scale -/

/-- Candidate primes lie in `primesIoc 1 (exp(L^{0.45}))`. -/
theorem candidatePrimes_subset {x : ℝ} (hL : 1 ≤ Real.log x) :
    candidatePrimes x ⊆ primesIoc 1 (Real.exp (Real.log x ^ᵣ (45 / 100))) := fun p hp => by
  obtain ⟨hpp, -, hle⟩ := mem_candidatePrimes hL hp
  exact mem_primesIoc_one.2 ⟨hpp, hle⟩

section
variable {E x : ℝ} (hL : 1 ≤ Real.log x)
include hL

/-- `∑_P log p / p ≤ L^{0.45} + E`, by Mertens' first theorem. -/
theorem sum_candidate_log_le (hE : ∀ y z : ℝ, 1 ≤ y → y ≤ z →
      |∑ p ∈ primesIoc y z, Real.log p / p - Real.log (z / y)| ≤ E) :
    ∑ p ∈ candidatePrimes x, Real.log p / p ≤ Real.log x ^ᵣ (45 / 100) + E := by
  have hz : (1 : ℝ) ≤ Real.exp (Real.log x ^ᵣ (45 / 100)) := Real.one_le_exp <| by positivity
  have h := hE 1 _ le_rfl hz
  rw [div_one, Real.log_exp, abs_le] at h
  refine (sum_le_sum_of_subset_of_nonneg (candidatePrimes_subset hL) fun p hp _ => ?_).trans
    <| by linarith [h.2]
  have := (mem_primesIoc_one.1 hp).1.one_lt.le
  have : 0 ≤ Real.log p := Real.log_nonneg <| by exact_mod_cast this
  positivity

/-- `∑_P 1/p ≤ log(L^{0.45}/log 2) + E/log 2 + 1/2`, by Mertens' second theorem. -/
theorem sum_candidate_inv_le (hE : ∀ y z : ℝ, 2 ≤ y → y ≤ z →
      |∑ p ∈ primesIoc y z, (1 : ℝ) / p - Real.log (Real.log z / Real.log y)| ≤ E / Real.log y) :
    ∑ p ∈ candidatePrimes x, (1 : ℝ) / p ≤
      Real.log (Real.log x ^ᵣ (45 / 100) / Real.log 2) + E / Real.log 2 + 1 / 2 := by
  have hL45 : 1 ≤ Real.log x ^ᵣ (45 / 100) := Real.one_le_rpow hL <| by norm_num
  have hz : (2 : ℝ) ≤ Real.exp (Real.log x ^ᵣ (45 / 100)) := by
    have := Real.add_one_le_exp (Real.log x ^ᵣ (45 / 100)); linarith
  have h := hE 2 _ le_rfl hz
  rw [Real.log_exp, abs_le] at h
  have hsplit := sum_primesIoc_add ((1 : ℝ) / ·) (show (1 : ℝ) ≤ 2 by norm_num) hz
  have h12 : ∑ p ∈ primesIoc 1 2, (1 : ℝ) / p ≤ 1 / 2 := by
    have : primesIoc 1 2 = {2} := by
      ext p
      rw [mem_primesIoc, mem_singleton]
      constructor
      · rintro ⟨hp, h1, h2⟩
        have := hp.two_le
        have : p ≤ 2 := by exact_mod_cast h2
        omega
      · rintro rfl; norm_num
    rw [this, sum_singleton]; norm_num
  refine (sum_le_sum_of_subset_of_nonneg (candidatePrimes_subset hL) fun p _ _ => by
    positivity).trans ?_
  linarith [h.2]

end

/-- The grid reaches `M`: `M ≤ x^γ (1 + δ)^A` for `A = ⌈2 log(M + 1)/δ⌉`. -/
theorem gridPt_ge {x γ δ : ℝ} (hxγ : 1 ≤ x ^ γ) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (N : ℕ) :
    (N : ℝ) ≤ gridPt x γ δ ⌈2 * Real.log (N + 1) / δ⌉₊ := by
  unfold gridPt
  set A := ⌈2 * Real.log (N + 1) / δ⌉₊
  have hexp : Real.exp (δ / 2) ≤ 1 + δ := by
    have h := Real.abs_exp_sub_one_sub_id_le <| show |δ / 2| ≤ 1 by
      grind
    rw [abs_le] at h
    nlinarith
  have hA : 2 * Real.log (N + 1) / δ ≤ A := Nat.le_ceil _
  have h1 := calc _ = Real.exp (Real.log <| N + 1) := Real.exp_log (by positivity) |>.symm
      _ ≤ Real.exp (A * (δ / 2)) := by
          apply Real.exp_le_exp.2
          rw [div_le_iff₀ hδ0] at hA
          nlinarith
      _ ≤ (1 + δ) ^ A := le_of_eq_of_le (by rw [← Real.exp_nat_mul]) <| pow_le_pow_left₀ (by positivity) hexp A
  have : (1 + δ) ^ A ≤ x ^ γ * (1 + δ) ^ A := le_mul_of_one_le_left (by positivity) hxγ
  linarith

/-- The `P`-numbers are rare: `w^θ ∏_P (1 - p^{-θ})⁻¹ ≤ (c₃ / log Y) w` for `w ≥ x^γ`, with
`θ = 1 - L^{-0.45}`, once `γ L^{0.55}` beats `2e ∑_P 1/p + log(log Y / c₃)`. -/
theorem rankin_small {x γ c₃ S₀ : ℝ} (hx : 1 < x) (hL : 1 ≤ Real.log x)
    (hL28 : 2 ≤ Real.log x ^ᵣ (28 / 100))
    (hc₃ : 0 < c₃) (hlogY : 0 < Real.log (proxyCutoff x))
    (hS : ∑ p ∈ candidatePrimes x, (1 : ℝ) / p ≤ S₀)
    (hbig : 2 * Real.exp 1 * S₀ + Real.log (Real.log (proxyCutoff x) / c₃) ≤
      γ * Real.log x ^ᵣ (55 / 100))
    (w : ℝ) (hw : x ^ γ ≤ w) :
    w ^ (1 - Real.log x ^ᵣ (-(45 / 100))) *
        ∏ p ∈ candidatePrimes x, (1 - (p : ℝ) ^ (-(1 - Real.log x ^ᵣ (-(45 / 100)))))⁻¹ ≤
      c₃ / Real.log (proxyCutoff x) * w := by
  set η := Real.log x ^ᵣ (-(45 / 100)) with hη
  have hL0 : 0 < Real.log x := by linarith
  have hη0 : 0 < η := by positivity
  have hxγ : 0 < x ^ γ := by positivity
  have hw0 := lt_of_lt_of_le hxγ hw
  -- `w^{1-η} ≤ w exp(-γ L^{0.55})`
  have hwθ : w ^ (1 - η) ≤ w * Real.exp (-(γ * Real.log x ^ᵣ (55 / 100))) := by
    rw [Real.rpow_sub hw0, Real.rpow_one, div_eq_mul_inv]
    refine mul_le_mul_of_nonneg_left ?_ hw0.le
    rw [← Real.rpow_neg hw0.le]
    exact le_of_le_of_eq (Real.rpow_le_rpow_of_nonpos hxγ hw <| by linarith) <| by
          rw [← Real.rpow_mul <| by linarith, Real.rpow_def_of_pos <| by linarith]
          congr 1
          have e : Real.log x * η = Real.log x ^ᵣ (55 / 100) := by
            rw [hη, ← Real.rpow_one_add' hL0.le <| by norm_num]; norm_num
          grind
  -- `p^{-θ} ≤ e/p` on the candidate primes
  have hpθ : ∀ p ∈ candidatePrimes x, (p : ℝ) ^ (-(1 - η)) ≤ Real.exp 1 * (1 / p) := by
    intro p hp
    obtain ⟨hpp, hlo, hle⟩ := mem_candidatePrimes hL hp
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hpp.pos
    rw [show -(1 - η) = η + -1 by ring, Real.rpow_add hp0, Real.rpow_neg_one, ← div_eq_mul_inv,
      mul_one_div]
    refine div_le_div_of_nonneg_right ?_ hp0.le
    rw [Real.rpow_def_of_pos hp0]
    apply Real.exp_le_exp.2
    have hlogp : Real.log p ≤ Real.log x ^ᵣ (45 / 100) := by
      rw [← Real.log_exp (Real.log x ^ᵣ (45 / 100))]
      exact Real.log_le_log hp0 hle
    calc _ ≤ _ :=
          mul_le_mul_of_nonneg_right hlogp hη0.le
      _ = 1 := by
          rw [hη, ← Real.rpow_add hL0]; norm_num
  have hhalf : ∀ p ∈ candidatePrimes x, (p : ℝ) ^ (-(1 - η)) ≤ 1 / 2 := by
    intro p hp
    obtain ⟨hpp, hlo, -⟩ := mem_candidatePrimes hL hp
    have hp6 : (6 : ℝ) ≤ p := by
      have h2 : (2.7 : ℝ) ≤ Real.exp 1 := by have := Real.exp_one_gt_d9; linarith
      have h3 : Real.exp 2 ≤ Real.exp (Real.log x ^ᵣ (28 / 100)) := Real.exp_le_exp.2 hL28
      have h4 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      nlinarith
    have := hpθ p hp
    have : Real.exp 1 * (1 / p) ≤ 1 / 2 := by
      have := Real.exp_one_lt_d9
      rw [mul_one_div, div_le_div_iff₀ (by linarith) <| by norm_num]; linarith
    linarith
  have hPiθ : ∏ p ∈ candidatePrimes x, (1 - (p : ℝ) ^ (-(1 - η)))⁻¹ ≤
      Real.exp (2 * Real.exp 1 * S₀) := by
    refine prod_inv_one_sub_le_exp _ _ (fun p hp => by positivity) hhalf |>.trans ?_
    apply Real.exp_le_exp.2
    have : ∑ p ∈ candidatePrimes x, (p : ℝ) ^ (-(1 - η)) ≤ Real.exp 1 * S₀ := by
      rw [← mul_le_mul_iff_of_pos_left <| show (0 : ℝ) < 1 by norm_num]
      calc _
          ≤ ∑ p ∈ candidatePrimes x, Real.exp 1 * (1 / p) := by
            rw [one_mul]; exact sum_le_sum hpθ
        _ = Real.exp 1 * ∑ p ∈ candidatePrimes x, (1 : ℝ) / p := by rw [mul_sum]
      rw [one_mul]; gcongr
    linarith
  calc _ ≤ w * Real.exp (2 * Real.exp 1 * S₀ - γ * Real.log x ^ᵣ (55 / 100)) :=
      le_of_le_of_eq (mul_le_mul hwθ hPiθ (prod_nonneg fun p hp => by have := hhalf p hp; rw [inv_nonneg]; linarith) <| by positivity) <| by
        rw [mul_assoc, ← Real.exp_add]; ring_nf
    _ ≤ w * Real.exp (-Real.log (Real.log (proxyCutoff x) / c₃)) := by
        gcongr; linarith
    _ = _ := by
        rw [Real.exp_neg, Real.exp_log <| by positivity, inv_div, mul_comm]

end

/-!
# Collecting the bounds

With `u = L^{1/200}` bounding every factor of size `L^{o(1)}`,

  `j B₄ ≤ C₄ x L^{-3} u⁴`  and  `j B₅ ≤ C₅ x L^{-1.1} u⁶`,

so that `|Comp_j - Prox_j| ≤ (C₄ + C₅)(x/L) L^{-1/20}`.
-/

section
variable {q : ℝ} {K : ℕ}

/-- The E4 bound against the fudge factor `u`. -/
theorem bound4_le {CN c E₂ κ CΦ C₂ : ℝ} {M : ℕ → ℝ} {x γ : ℝ} {A r : ℕ}
    {u : ℝ} (hx : 1 < x) (hκ : 1 < κ) (hL : 1 ≤ Real.log x) (hu : 1 ≤ u) (hM0 : 0 ≤ M 0)
    (hM1 : 0 ≤ M 1) (hC₂ : 0 ≤ C₂)
    (hSE0 : 0 ≤ endBound q K CN c E₂ x) (hF1 : endBound q K CN c E₂ x ≤ u)
    (hF2 : 2 ^ (K * inertPerCluster K CN x) * normBound q K CN c E₂ x ≤ u)
    (hF2' : 0 ≤ normBound q K CN c E₂ x)
    (hF3 : (r + 2 : ℝ) ≤ u)
    (hF4 : ((r + 1 : ℕ) * recipSum x γ ⌊κ * x + 1⌋₊ + highProd x ⌊κ * x + 1⌋₊ (r + 1 : ℕ)) ^
      (r + 1) ≤ u)
    (hF4' : 0 ≤ (r + 1 : ℕ) * recipSum x γ ⌊κ * x + 1⌋₊ + highProd x ⌊κ * x + 1⌋₊ (r + 1 : ℕ))
    (hF5 : (recipSum x γ ⌊κ * x + 1⌋₊ + highProd x ⌊κ * x + 1⌋₊ 1) ^ (r + 1) ≤ u)
    (hF5' : 0 ≤ recipSum x γ ⌊κ * x + 1⌋₊ + highProd x ⌊κ * x + 1⌋₊ 1)
    (hF6 : logLog x ^ (CΦ * 1) ≤ u)
    (hN : (⌊κ * x + 1⌋₊ : ℝ) ≤ 2 * κ * x) (hA : (A : ℝ) ≤ 5 * Real.log x ^ 4)
    (hτ : (3 * Real.log x ^ᵣ (-3) * (κ * x + 1) + 1) / x ≤ 7 * κ * Real.log x ^ᵣ (-3))
    (hκx : 4 * (κ * x + 1) ≤ 8 * κ * x) :
    (r + 2 : ℝ) * bound4 q K CN c E₂ κ CΦ C₂ M x γ (Real.log x ^ᵣ (-3)) A (r + 1) ≤
      (2 * κ * M 0 + 25 * M 0 * C₂ * κ + 56 * κ ^ 2 * M 1) * x * Real.log x ^ᵣ (-3) *
        u ^ 4 := by
  set L := Real.log x
  have hL0 : 0 < L := by linarith
  set w := L ^ᵣ (-3) with hw
  have hL3 : L ^ᵣ 3 = L ^ (3 : ℕ) := by exact_mod_cast Real.rpow_natCast L 3
  have hwinv : w = (L ^ (3 : ℕ))⁻¹ := by rw [hw, Real.rpow_neg hL0.le, hL3]
  have hLm12 : L ^ᵣ (-12) = (L ^ (12 : ℕ))⁻¹ := by
    rw [Real.rpow_neg hL0.le]; congr 1; exact_mod_cast Real.rpow_natCast L 12
  -- the three terms
  have hT1 : M 0 * endBound q K CN c E₂ x * (⌊κ * x + 1⌋₊ / L ^ᵣ 3) *
      ((r + 1 : ℕ) * recipSum x γ ⌊κ * x + 1⌋₊ + highProd x ⌊κ * x + 1⌋₊ (r + 1 : ℕ)) ^ (r + 1) ≤
      M 0 * u * (2 * κ * x * w) * u := by
    have hNw : (⌊κ * x + 1⌋₊ : ℝ) / L ^ᵣ 3 ≤ 2 * κ * x * w := by
      rw [hwinv, hL3, ← div_eq_mul_inv]
      exact div_le_div_of_nonneg_right hN <| by positivity
    gcongr
  have hT2 : (A : ℝ) ^ 2 * (M 0 * (2 ^ (K * inertPerCluster K CN x) *
      normBound q K CN c E₂ x * (C₂ * (κ * x) * L ^ᵣ (-12)))) ≤
      25 * M 0 * C₂ * κ * x * w * u := by
    have hA2 : (A : ℝ) ^ 2 ≤ 25 * L ^ 8 := by
      exact le_of_le_of_eq (pow_le_pow_left₀ (Nat.cast_nonneg A) hA 2) <| by ring
    have hL8 : L ^ 8 * L ^ᵣ (-12) ≤ w := by
      rw [hLm12, hwinv]
      rw [show L ^ 8 * (L ^ (12 : ℕ))⁻¹ = (L ^ (4 : ℕ))⁻¹ by field_simp]
      exact inv_anti₀ (by positivity) <| pow_le_pow_right₀ hL <| by norm_num
    have hLr : 0 ≤ L ^ᵣ (-12) := by positivity
    calc _
        ≤ 25 * L ^ 8 * (M 0 * (u * (C₂ * (κ * x) * L ^ᵣ (-12)))) := by gcongr
      _ = 25 * M 0 * C₂ * κ * x * u * (L ^ 8 * L ^ᵣ (-12)) := by ring
      _ ≤ 25 * M 0 * C₂ * κ * x * u * w := by gcongr
      _ = _ := by ring
  have hT3 : M 1 * logLog x ^ (CΦ * 1) * ((3 * L ^ᵣ (-3) * (κ * x + 1) + 1) / x) *
      endBound q K CN c E₂ x * (4 * (κ * x + 1)) *
      (recipSum x γ ⌊κ * x + 1⌋₊ + highProd x ⌊κ * x + 1⌋₊ 1) ^ (r + 1) ≤
      M 1 * u * (7 * κ * w) * u * (8 * κ * x) * u := by
    have hτ0 : 0 ≤ (3 * L ^ᵣ (-3) * (κ * x + 1) + 1) / x := by positivity
    have hT0 : 0 ≤ logLog x ^ (CΦ * 1) := Real.rpow_nonneg (Real.log_nonneg hL) _
    gcongr
  unfold bound4
  have hsum := add_le_add (add_le_add hT1 hT2) hT3
  calc _ ≤ (2 * κ * M 0 * u ^ 3 + 25 * M 0 * C₂ * κ * u ^ 2 + 56 * κ ^ 2 * M 1 * u ^ 4) * x * w :=
      le_of_le_of_eq (mul_le_mul_of_nonneg_left hsum (by positivity) |>.trans <| mul_le_mul_of_nonneg_right hF3 <| by positivity) <| by
        ring
    _ ≤ (2 * κ * M 0 * u ^ 4 + 25 * M 0 * C₂ * κ * u ^ 4 + 56 * κ ^ 2 * M 1 * u ^ 4) * x * w := by
        have h3 : u ^ 3 ≤ u ^ 4 := pow_le_pow_right₀ hu <| by norm_num
        have h2 : u ^ 2 ≤ u ^ 4 := pow_le_pow_right₀ hu <| by norm_num
        gcongr
    _ = _ := by ring

/-- The E5 bound against the fudge factor `u`. -/
theorem bound5_le {CN c E₂ κ : ℝ} {M : ℕ → ℝ} {x γ cW SP c₃ CW : ℝ}
    {K' r : ℕ} {u : ℝ} (hx : 1 < x) (hκ : 1 < κ) (hL : 1 ≤ Real.log x) (hu : 1 ≤ u)
    (hM0 : 0 ≤ M 0) (hc₃ : 0 < c₃) (hCW : 0 ≤ CW) (hγ : 0 < γ)
    (hSE0 : 0 ≤ endBound q K CN c E₂ x) (hF1 : endBound q K CN c E₂ x ≤ u)
    (hF3 : (r + 2 : ℝ) ≤ u) (hcW0 : 0 ≤ cW) (hcW : cW ≤ CW * u / Real.log x)
    (hN : (⌊κ * x + 1⌋₊ : ℝ) ≤ 2 * κ * x) (hP0 : 0 ≤ highProd x ⌊κ * x + 1⌋₊ 1)
    (hPr : highProd x ⌊κ * x + 1⌋₊ 1 ^ r ≤ u) (hP1 : highProd x ⌊κ * x + 1⌋₊ 1 ≤ u)
    (hK' : (K' : ℝ) ≤ 3 * Real.log x ^ᵣ (9 / 10)) (hSP0 : 0 ≤ SP)
    (hSP : SP ≤ 2 * Real.log x ^ᵣ (45 / 100))
    (hY0 : 0 ≤ Real.log (proxyCutoff x)) (hY : Real.log (proxyCutoff x) ≤ Real.log x)
    (hγ2 : 1 / γ ^ 2 ≤ u) :
    (r + 2 : ℝ) * bound5 q K CN c E₂ κ M x γ cW SP c₃ K' r ≤
      2 * κ * M 0 * CW * (6 * CW + 4 / c₃) * x * Real.log x ^ᵣ (-1) *
        Real.log x ^ᵣ (-(1 / 10)) * u ^ 6 := by
  set L := Real.log x
  have hL0 : 0 < L := by linarith
  set e := L ^ᵣ (-(1 / 10)) with he
  have he0 : 0 < e := by positivity
  have hLinv := Real.rpow_neg_one L
  -- the strip term
  have hstrip : 2 * cW * K' ≤ 6 * CW * u * e := by
    calc _ ≤ 2 * (CW * u / L) * (3 * L ^ᵣ (9 / 10)) := by gcongr
      _ = 6 * CW * u * (L ^ᵣ (9 / 10) / L) := by ring
    rw [show L ^ᵣ (9 / 10) / L = e by
        rw [he, div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hL0]; norm_num]
  -- the candidate-logarithm term
  have hlogt : 2 * SP * highProd x ⌊κ * x + 1⌋₊ 1 * (Real.log (proxyCutoff x) / c₃) /
      (γ ^ 2 * L ^ᵣ (19 / 10)) ≤ 4 / c₃ * u ^ 2 * e := by
    have hL19 : 0 < L ^ᵣ (19 / 10) := by positivity
    have h1 : L ^ᵣ (45 / 100) * L / L ^ᵣ (19 / 10) ≤ e := by
      rw [← Real.rpow_add_one hL0.ne', ← Real.rpow_sub hL0, he]
      exact Real.rpow_le_rpow_of_exponent_le hL <| by norm_num
    calc _
        = 2 * SP * highProd x ⌊κ * x + 1⌋₊ 1 * (Real.log (proxyCutoff x) / c₃) *
            (1 / γ ^ 2) / L ^ᵣ (19 / 10) := by
          field_simp
      _ ≤ 2 * (2 * L ^ᵣ (45 / 100)) * u * (L / c₃) * u / L ^ᵣ (19 / 10) := by
          gcongr
      _ = 4 / c₃ * u ^ 2 * (L ^ᵣ (45 / 100) * L / L ^ᵣ (19 / 10)) := by ring
    gcongr
  have hbr : 2 * cW * K' + 2 * SP * highProd x ⌊κ * x + 1⌋₊ 1 *
      (Real.log (proxyCutoff x) / c₃) / (γ ^ 2 * L ^ᵣ (19 / 10)) ≤
      (6 * CW + 4 / c₃) * u ^ 2 * e := by
    have : 6 * CW * u * e ≤ 6 * CW * u ^ 2 * e := by
      have : u ≤ u ^ 2 := by nlinarith
      gcongr
    nlinarith
  unfold bound5
  have hcWN : cW * ⌊κ * x + 1⌋₊ ≤ CW * u / L * (2 * κ * x) := by gcongr
  calc _
      = (r + 2 : ℝ) * (M 0 * endBound q K CN c E₂ x * (cW * ⌊κ * x + 1⌋₊) *
          highProd x ⌊κ * x + 1⌋₊ 1 ^ r * (2 * cW * K' + 2 * SP * highProd x ⌊κ * x + 1⌋₊ 1 *
            (Real.log (proxyCutoff x) / c₃) / (γ ^ 2 * L ^ᵣ (19 / 10)))) := by ring
    _ ≤ u * (M 0 * u * (CW * u / L * (2 * κ * x)) * u * ((6 * CW + 4 / c₃) * u ^ 2 * e)) := by
        gcongr
    _ = 2 * κ * M 0 * CW * (6 * CW + 4 / c₃) * x * L⁻¹ * e * u ^ 6 := by
        field_simp
  rw [hLinv]

end

/-- Combining the two bounds with `u = L^{1/200}`. -/
theorem combine_le {x C₄ C₅ : ℝ} (hL : 1 ≤ Real.log x) (hx : 0 < x) (hC₄ : 0 ≤ C₄)
    (hC₅ : 0 ≤ C₅) :
    C₄ * x * Real.log x ^ᵣ (-3) * (Real.log x ^ᵣ (1 / 200)) ^ 4 +
        C₅ * x * Real.log x ^ᵣ (-1) * Real.log x ^ᵣ (-(1 / 10)) *
          (Real.log x ^ᵣ (1 / 200)) ^ 6 ≤
      (C₄ + C₅) * (x / Real.log x) * Real.log x ^ᵣ (-(1 / 20)) := by
  set L := Real.log x
  have hL0 : 0 < L := by linarith
  have hu4 : (L ^ᵣ (1 / 200)) ^ 4 = L ^ᵣ (4 / 200) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hL0.le]; norm_num
  have hu6 : (L ^ᵣ (1 / 200)) ^ 6 = L ^ᵣ (6 / 200) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hL0.le]; norm_num
  have hdiv : x / L = x * L ^ᵣ (-1) := by rw [Real.rpow_neg_one, div_eq_mul_inv]
  have h1 : L ^ᵣ (-3) * L ^ᵣ (4 / 200) ≤ L ^ᵣ (-1) * L ^ᵣ (-(1 / 20)) := by
    rw [← Real.rpow_add hL0, ← Real.rpow_add hL0]
    exact Real.rpow_le_rpow_of_exponent_le hL <| by norm_num
  have h2 : L ^ᵣ (-1) * L ^ᵣ (-(1 / 10)) * L ^ᵣ (6 / 200) ≤
      L ^ᵣ (-1) * L ^ᵣ (-(1 / 20)) := by
    rw [← Real.rpow_add hL0, ← Real.rpow_add hL0, ← Real.rpow_add hL0]
    exact Real.rpow_le_rpow_of_exponent_le hL <| by norm_num
  rw [hu4, hu6, hdiv]
  have e1 : C₄ * x * L ^ᵣ (-3) * L ^ᵣ (4 / 200) =
      C₄ * x * (L ^ᵣ (-3) * L ^ᵣ (4 / 200)) := by ring
  have e2 : C₅ * x * L ^ᵣ (-1) * L ^ᵣ (-(1 / 10)) * L ^ᵣ (6 / 200) =
      C₅ * x * (L ^ᵣ (-1) * L ^ᵣ (-(1 / 10)) * L ^ᵣ (6 / 200)) := by ring
  rw [e1, e2]
  have := mul_le_mul_of_nonneg_left h1 <| show 0 ≤ C₄ * x by positivity
  have := mul_le_mul_of_nonneg_left h2 <| show 0 ≤ C₅ * x by positivity
  nlinarith

end Erdos408.TypeII
