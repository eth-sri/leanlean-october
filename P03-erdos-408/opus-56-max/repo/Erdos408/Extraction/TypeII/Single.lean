module

public import Erdos408.Extraction.TypeII.Taylor

/-!
# One telescoping step of E4

The step replaces one prime factor `m` by the proxy, with the other `r = j - 1` factors (each
a prime above `x^γ` or a proxy) aggregated into the companion `β`:

  `∑_{m, n ≤ M} Ψ(m n) α(m) β(n)`,  `Ψ(h) = Φ((h - 1)/x) P(h - 1)(f_𝔟 - C_𝔟)(h - 1)`,

with `α = [prime, > x^γ] - a_j^0`. Clip `β` at `L³` (the tail is controlled by the mean
square `∑ β²/n`), cut `(m, n)` into the cells of the grid `λ_a = x^γ (1 + δ)^a`, freeze the
cutoff on each box, and bound each box by the Type II estimate.
-/

@[expose] public section

namespace Erdos408.TypeII

open Finset

section

variable {x γ : ℝ} {j : ℕ}

/-- The facts used about one factor weight `v ∈ {a_j^0, [prime, > x^γ]}`. -/
structure FactorWeight (x γ : ℝ) (j : ℕ) (w : ℕ → ℝ) : Prop where
  nonneg : ∀ m, 0 ≤ w m
  le_one : ∀ m, w m ≤ 1
  le_damped : ∀ m, 1 ≤ m → w m ≤ dampedWeight x j m
  support : ∀ m, w m ≠ 0 →
    x ^ γ < m ∧ ∀ p ∈ m.primeFactors, Real.exp (Real.log x ^ (28 / 100 : ℝ)) ≤ p

/-- The prime weight is a factor weight. -/
theorem factorWeight_prime (hL : 1 ≤ Real.log x)
    (hYP : Real.exp (Real.log x ^ (45 / 100 : ℝ)) < proxyCutoff x)
    (hYγ : proxyCutoff x ≤ x ^ γ)
    (hexpγ : Real.exp (Real.log x ^ (28 / 100 : ℝ)) ≤ x ^ γ) :
    FactorWeight x γ j (primeWeight x γ) where
  nonneg := (by
      intro m
      unfold primeWeight
      positivity)
  le_one := (by
      intro m
      unfold primeWeight
      grind)
  le_damped m _ := (by
      unfold primeWeight
      split_ifs with h
      · rw [show dampedWeight x j m = 1 by
          have hpp := h.1
          rw [dampedWeight_eq_cmul x j hpp.ne_zero, cmul_prime _ hpp, proxyLoc_of_gt hL hYP (lt_of_le_of_lt hYγ h.2)]]
      · exact dampedWeight_nonneg x j m)
  support m h := by
    unfold primeWeight at h
    split_ifs at h with hm
    · refine ⟨hm.2, fun p hp => ?_⟩
      rw [Nat.Prime.primeFactors hm.1, mem_singleton] at hp
      grind
    grind

/-- The unstripped proxy is a factor weight. -/
theorem factorWeight_unstripped (hx : 1 < x) (hL : 1 ≤ Real.log x) (hγ : 0 < γ) (hj : 1 ≤ j)
    (hY : 1 ≤ (∏ p ∈ primesIcc 2 (proxyCutoff x), (1 - (1 : ℝ) / p)) * (γ * Real.log x))
    (hexpY : Real.exp (Real.log x ^ (28 / 100 : ℝ)) ≤ proxyCutoff x) :
    FactorWeight x γ j (unstrippedProxy x γ j) where
  nonneg m := (unstrippedProxy_le_one hx hL hγ hj hY m).1
  le_one m := (unstrippedProxy_le_one hx hL hγ hj hY m).2
  le_damped m _ := (by
      obtain ⟨-, h1⟩ := unstrippedProxy_le hx hL hγ hj m
      refine h1.trans ?_
      obtain ⟨-, hPiD⟩ := prod_le_dampedDensity hL hj
      have hγL : 0 < γ * Real.log x := by positivity
      have hg := dampedWeight_nonneg x j m
      calc _
          ≤ _ :=
            div_le_self (by positivity) (show 1 ≤ dampedDensity x j * (γ * Real.log x) by nlinarith)
        _ ≤ _ := by grind)
  support m h := by
    unfold unstrippedProxy at h
    split_ifs at h with hxm
    · refine ⟨hxm, fun p hp => ?_⟩
      have hg : dampedWeight x j m ≠ 0 := by grind
      by_cases hpP : p ∈ candidatePrimes x
      · exact (mem_candidatePrimes hL hpP).2.1
      · unfold dampedWeight at hg
        split_ifs at hg with hrough
        · have hpm : p ∈ (candidateStrip x m).primeFactors := by
            rw [candidateStrip, primeFactors_stripPrimes, mem_filter]
            grind
          grind
        grind
    grind

/-- Facts about the companion of factor weights. -/
theorem tupleWeight_support {r : ℕ} (hr : 1 ≤ r) {V : Fin r → ℕ → ℝ}
    (hV : ∀ k, FactorWeight x γ j (V k)) {N n : ℕ}
    (h : tupleWeight (Icc 1 N) V n ≠ 0) :
    x ^ γ < n ∧ ∀ p ∈ n.primeFactors, Real.exp (Real.log x ^ (28 / 100 : ℝ)) ≤ p := by
  obtain ⟨m, hmS, hprod, hne⟩ := show ∃ m : Fin r → ℕ, (∀ k, m k ∈ Finset.Icc 1 N) ∧ ∏ k, m k = n ∧ ∀ k, V k (m k) ≠ 0 by
      obtain ⟨m, hm, hne⟩ := exists_ne_zero_of_sum_ne_zero h
      obtain ⟨hmS, hprod⟩ := mem_filter.1 hm
      exact ⟨m, Fintype.mem_piFinset.1 hmS, hprod, fun k hk => hne (prod_eq_zero (mem_univ k) hk)⟩
  refine ⟨?_, fun p hp => ?_⟩
  · rw [← hprod]
    calc _ < _ := ((hV ⟨0, hr⟩).support _ (hne ⟨0, hr⟩)).1
      _ ≤ _ := by
          exact_mod_cast Finset.single_le_prod (fun k _ => (show ∀ k, 1 ≤ m k by grind) k) (mem_univ _)
  · rw [← hprod] at hp
    obtain ⟨hpp, hpd, -⟩ := Nat.mem_primeFactors.1 hp
    obtain ⟨k, -, hpk⟩ := (Prime.dvd_finsetProd_iff hpp.prime _).1 hpd
    exact ((hV k).support _ (hne k)).2 p (Nat.mem_primeFactors.2 ⟨hpp, hpk, by grind⟩)

end

/-! ### The summand `Ψ` -/

/-- The summand `Ψ(h) = Φ((h - 1)/x) E(h - 1)`. -/
noncomputable def cutPsi (Φ : ℝ → ℝ) (E : ℕ → ℝ) (x) (h : ℕ)  :=
  Φ ((h - 1) / x) * E (h - 1)

section

variable {κ CΦ x : ℝ} {M : ℕ → ℝ} {Φ : ℝ → ℝ} {E : ℕ → ℝ}

variable (hΦ : IsCutoff κ CΦ M x Φ) (hx : 0 < x) (hκ : 0 < κ)
include hΦ hx hκ

theorem cutPsi_eq_zero {h : ℕ}
    (hh : ⌊κ * x + 1⌋₊ < h) : cutPsi Φ E x h = 0 := by
  unfold cutPsi
  by_contra hne
  have h1 := (hΦ.2.2.1 _ (show Φ (((h : ℝ) - 1) / x) ≠ 0 by grind)).2
  rw [div_le_iff₀ hx] at h1
  linarith [(Nat.floor_lt (by positivity)).1 hh]

/-- `|Ψ(h)| ≤ M₀ S_E` when `|E| ≤ S_E` on `[1, x²]`, `κ x ≤ x²` and `κ ≤ x`. -/
theorem abs_cutPsi_le
    (hκx : κ * x ≤ x ^ 2) (hxκ : κ ≤ x) {SE } (hSE0 : 0 ≤ SE)
    (hSE : ∀ h : ℕ, 1 ≤ h → h ≤ x ^ 2 → |E h| ≤ SE) (h : ℕ) :
    |cutPsi Φ E x h| ≤ M 0 * SE := by
  unfold cutPsi
  have hM0 := fun y => by
    have := hΦ.2.2.2 0 y
    simpa using this
  have hM00 : 0 ≤ M 0 := (abs_nonneg _).trans (hM0 0)
  by_cases hΦ0 : Φ (((h : ℝ) - 1) / x) = 0
  · rw [hΦ0, zero_mul, abs_zero]
    positivity
  obtain ⟨h1, h2⟩ := hΦ.2.2.1 _ hΦ0
  rw [le_div_iff₀ hx] at h1
  rw [div_le_iff₀ hx] at h2
  have hx1 : 1 ≤ κ⁻¹ * x := by
    rw [← div_eq_inv_mul, le_div_iff₀ hκ]; linarith
  have hh : 2 ≤ h := by
    have : (2 : ℝ) ≤ h := by linarith
    exact_mod_cast this
  have hcast : (h - 1 : ℕ) = (h : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
  rw [abs_mul]
  refine mul_le_mul (hM0 _) (hSE _ (by omega) ?_) (abs_nonneg _) hM00
  linarith

end

/-! ### One box -/

/-- One box: the frozen main term plus the cutoff variation. -/
theorem abs_box_term_le {q cw : ℝ} {K } {CN c Ch Cj κ CΦ C₂ x 𝒩 SE } {M }
    {Φ } {k : ℕ} {u v : Fin (k + 1) → ℝ} {B }
    (hE : EndpointData q cw K CN x u v B 𝒩) (hbox : BoxBound q K c Ch Cj κ C₂ x)
    (hC₂ : 0 ≤ C₂) (hΦ : IsCutoff κ CΦ M x Φ) (hκ : 1 < κ) (hx : 1 < x)
    (hxγ : 1 ≤ x ^ presieveExponent c Ch x) (hsq : 4 * (κ * x + 1) ≤ x ^ 2)
    (hSE0 : 0 ≤ SE)
    (hSE : ∀ h : ℕ, 1 ≤ h → (h : ℝ) ≤ x ^ 2 → |endpoint q cw K CN x u v B h| ≤ SE)
    {lam mu δ } (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hlam : x ^ presieveExponent c Ch x ≤ lam)
    (hmu : x ^ presieveExponent c Ch x ≤ mu) {j : ℕ} (hj1 : 1 ≤ j)
    (hj2 : j ≤ Cj * logLogLog x + 1)
    (hα : ∀ m, |primeProxyDiff x (presieveExponent c Ch x) j m| ≤ 1) (β βc : ℕ → ℝ)
    (hβc : ∀ n, βc n ≠ 0 → (∀ p ∈ n.primeFactors, Real.exp (Real.log x ^ (28 / 100 : ℝ)) ≤ p) ∧
      0 ≤ βc n ∧ βc n ≤ Real.log x ^ (3 : ℝ))
    (hββ : ∀ n, 0 ≤ βc n ∧ βc n ≤ β n) :
    |∑ m ∈ Ioc ⌊lam⌋₊ ⌊lam * (1 + δ)⌋₊, ∑ n ∈ Ioc ⌊mu⌋₊ ⌊mu * (1 + δ)⌋₊,
        cutPsi Φ (endpoint q cw K CN x u v B) x (m * n) *
          primeProxyDiff x (presieveExponent c Ch x) j m * βc n| ≤
      M 0 * ((clusterSets K (inertPerCluster K CN x)).card * 𝒩 *
        (C₂ * (κ * x) * Real.log x ^ (-12 : ℝ))) +
      ∑ m ∈ Ioc ⌊lam⌋₊ ⌊lam * (1 + δ)⌋₊, ∑ n ∈ Ioc ⌊mu⌋₊ ⌊mu * (1 + δ)⌋₊,
        (if (m * n : ℝ) ≤ 4 * (κ * x + 1) then
          M 1 * logLog x ^ (CΦ * 1) * ((3 * δ * (κ * x + 1) + 1) / x) else 0) * SE * β n := by
  set γ := presieveExponent c Ch x
  set E := endpoint q cw K CN x u v B
  set α := primeProxyDiff x γ j
  have hx0 : 0 < x := by linarith
  have hM0 := fun y => by simpa using hΦ.2.2.2 0 y
  have hM00 : 0 ≤ M 0 := (abs_nonneg _).trans (hM0 0)
  have hLr : 0 ≤ Real.log x ^ (-12 : ℝ) := Real.rpow_nonneg (Real.log_pos hx).le _
  -- split off the frozen cutoff
  rw [show ∑ m ∈ Ioc ⌊lam⌋₊ ⌊lam * (1 + δ)⌋₊, ∑ n ∈ Ioc ⌊mu⌋₊ ⌊mu * (1 + δ)⌋₊, cutPsi Φ E x (m * n) * α m * βc n = Φ (lam * mu / x) * ∑ m ∈ Ioc ⌊lam⌋₊ ⌊lam * (1 + δ)⌋₊, ∑ n ∈ Ioc ⌊mu⌋₊ ⌊mu * (1 + δ)⌋₊, E (m * n - 1) * α m * βc n + ∑ m ∈ Ioc ⌊lam⌋₊ ⌊lam * (1 + δ)⌋₊, ∑ n ∈ Ioc ⌊mu⌋₊ ⌊mu * (1 + δ)⌋₊, (Φ (((m * n : ℕ) - 1) / x) - Φ (lam * mu / x)) * E (m * n - 1) * α m * βc n by
      rw [mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun m _ => ?_
      rw [mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun n _ => ?_
      unfold cutPsi
      ring]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · -- the frozen main term
    rw [abs_mul]
    by_cases hz : Φ (lam * mu / x) = 0
    · rw [hz, abs_zero, zero_mul]
      have : (0 : ℝ) ≤ (clusterSets K (inertPerCluster K CN x)).card * 𝒩 *
          (C₂ * (κ * x) * Real.log x ^ (-12 : ℝ)) :=
        mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hE.norm_pos.le)
          (mul_nonneg (mul_nonneg hC₂ (by positivity)) hLr)
      positivity
    obtain ⟨h1, h2⟩ := hΦ.2.2.1 _ hz
    rw [le_div_iff₀ hx0] at h1
    rw [div_le_iff₀ hx0] at h2
    refine mul_le_mul (hM0 _) ((show |∑ m ∈ Ioc ⌊lam⌋₊ ⌊lam * (1 + δ)⌋₊, ∑ n ∈ Ioc ⌊mu⌋₊ ⌊mu * (1 + δ)⌋₊, endpoint q cw K CN x u v B (m * n - 1) * primeProxyDiff x (presieveExponent c Ch x) j m * βc n| ≤ (clusterSets K (inertPerCluster K CN x)).card * 𝒩 * (C₂ * (lam * mu) * Real.log x ^ (-12 : ℝ)) by
        set γ := presieveExponent c Ch x
        set N' := inertPerCluster K CN x
        set 𝒮 := clusterSets K N'
        have hlam0 : 1 ≤ lam := hxγ.trans hlam
        set βb : ℕ → ℝ := fun n => if n ∈ Ioc ⌊mu⌋₊ ⌊mu * (1 + δ)⌋₊ then βc n else 0 with hβb
        rw [show ∑ m ∈ Ioc ⌊lam⌋₊ ⌊lam * (1 + δ)⌋₊, ∑ n ∈ Ioc ⌊mu⌋₊ ⌊mu * (1 + δ)⌋₊, endpoint q cw K CN x u v B (m * n - 1) * primeProxyDiff x γ j m * βc n = ∑ S ∈ 𝒮, 𝒩 * ∑ m ∈ Ioc ⌊lam⌋₊ ⌊lam * (1 + δ)⌋₊, ∑ n ∈ Icc ⌈mu⌉₊ ⌊2 * mu⌋₊, primeProxyDiff x γ j m * βb n * clampOne (monoRest q cw K x u v B S (m * n - 1) / 𝒩) * markedWeight Finset.univ q (fun i => band x (distExponent K x S i)) (m * n - 1) by
            rw [sum_congr rfl (show ∀ m ∈ Ioc ⌊lam⌋₊ ⌊lam * (1 + δ)⌋₊, ∑ n ∈ Ioc ⌊mu⌋₊ ⌊mu * (1 + δ)⌋₊, endpoint q cw K CN x u v B (m * n - 1) * primeProxyDiff x γ j m * βc n = ∑ n ∈ Icc ⌈mu⌉₊ ⌊2 * mu⌋₊, endpoint q cw K CN x u v B (m * n - 1) * primeProxyDiff x γ j m * βb n by grind [sum_Icc_ite_Ioc_real])]
            rw [sum_congr rfl fun m hm => sum_congr rfl fun n hn => (show ∀ m ∈ Ioc ⌊lam⌋₊ ⌊lam * (1 + δ)⌋₊, ∀ n ∈ Icc ⌈mu⌉₊ ⌊2 * mu⌋₊, endpoint q cw K CN x u v B (m * n - 1) * primeProxyDiff x γ j m * βb n = ∑ S ∈ 𝒮, 𝒩 * (primeProxyDiff x γ j m * βb n * clampOne (monoRest q cw K x u v B S (m * n - 1) / 𝒩) * markedWeight Finset.univ q (fun i => band x (distExponent K x S i)) (m * n - 1)) by
                intro m hm n hn
                obtain ⟨hh1, hh2⟩ := (show ∀ m ∈ Ioc ⌊lam⌋₊ ⌊lam * (1 + δ)⌋₊, ∀ n ∈ Icc ⌈mu⌉₊ ⌊2 * mu⌋₊, 1 ≤ m * n - 1 ∧ (m * n - 1 : ℕ) ≤ x ^ 2 by
                    intro m hm n hn
                    obtain ⟨hm1, hm2⟩ := mem_Ioc.1 hm
                    obtain ⟨hn1, hn2⟩ := mem_Icc.1 hn
                    have hlm : lam < m := (Nat.floor_lt (by linarith)).1 hm1
                    have hm2' : m ≤ lam * (1 + δ) := (Nat.le_floor_iff' (by
                      omega)).1 hm2
                    have hmun : mu ≤ n := Nat.ceil_le.1 hn1
                    have hn2' : n ≤ 2 * mu := (Nat.le_floor_iff (by linarith)).1 hn2
                    have hm2n' : 2 ≤ m * n := le_trans (by
                        have : (1 : ℝ) < m := by linarith
                        exact_mod_cast this) (Nat.le_mul_of_pos_right m (show 1 ≤ n by
                        have : (1 : ℝ) ≤ n := by linarith
                        exact_mod_cast this))
                    refine ⟨by omega, ?_⟩
                    rw [Nat.cast_sub (by omega)]
                    push_cast
                    have hmn : m * n ≤ lam * (1 + δ) * (2 * mu) :=
                      by gcongr
                    have h4 : lam * (1 + δ) * (2 * mu) ≤ 4 * (lam * mu) := by
                      have : lam * (1 + δ) * (2 * mu) = 2 * (1 + δ) * (lam * mu) := by ring
                      rw [this]
                      exact mul_le_mul_of_nonneg_right (by linarith) (by nlinarith)
                    linarith) m hm n hn
                rw [endpoint_eq_sum q cw hE.q_pos.ne' K CN x u v B, sum_mul, sum_mul]
                refine sum_congr rfl fun S hS => ?_
                have hR := hE.rest_le S hS _ hh1 hh2
                have hcl : 𝒩 * clampOne (monoRest q cw K x u v B S (m * n - 1) / 𝒩) =
                    monoRest q cw K x u v B S (m * n - 1) := by
                  rw [clampOne_of_abs_le (by rw [abs_div, abs_of_pos hE.norm_pos]; exact
                    (div_le_one hE.norm_pos).2 hR)]
                  grind
                grind) m hm n hn]
            simp only [mul_sum]
            rw [sum_congr rfl fun m _ => sum_comm, sum_comm]]
        calc _ ≤ ∑ S ∈ 𝒮, |𝒩 * _| := abs_sum_le_sum_abs _ _
          _ ≤ ∑ _S ∈ 𝒮, 𝒩 * (C₂ * (lam * mu) * Real.log x ^ (-12 : ℝ)) := by
              refine sum_le_sum fun S hS => ?_
              rw [abs_mul, abs_of_pos hE.norm_pos]
              exact mul_le_mul_of_nonneg_left ((show ∀ S ∈ 𝒮, |∑ m ∈ Ioc ⌊lam⌋₊ ⌊lam * (1 + δ)⌋₊, ∑ n ∈ Icc ⌈mu⌉₊ ⌊2 * mu⌋₊, primeProxyDiff x γ j m * βb n * clampOne (monoRest q cw K x u v B S (m * n - 1) / 𝒩) * markedWeight Finset.univ q (fun i => band x (distExponent K x S i)) (m * n - 1)| ≤ C₂ * (lam * mu) * Real.log x ^ (-12 : ℝ) by
                  intro S hS
                  have hwin := fun i => inertExponent_mem hE.one_le_K hE.logLog_pos hE.layout i.isLt ((fun c =>
                          mem_range.1 (((mem_clusterSets.1 hS) c).2 (distIndex_mem ((mem_clusterSets.1 hS) c).1))) i)
                  have hdisj := show ∀ (c c' : Fin K) (i i' : ℕ), i < N' → i' < N' → c ≠ c' ∨ i ≠ i' → Disjoint (band x (inertExponent K x c i)) (band x (inertExponent K x c' i')) by
                      have hK := hE.one_le_K
                      have hL := hE.log_gt
                      have hT := hE.logLog_pos
                      have hlay := hE.layout
                      intro c c' i i' hi hi' hne
                      rcases show inertExponent K x (↑c) i + 1 / logLog x ≤ inertExponent K x (↑c') i' ∨ inertExponent K x (↑c') i' + 1 / logLog x ≤ inertExponent K x (↑c) i by
                          unfold inertExponent
                          have hK' : (1 : ℝ) ≤ K := by exact_mod_cast hK
                          have hiN : (i : ℝ) ≤ N' := by exact_mod_cast hi.le
                          have hiN' : (i' : ℝ) ≤ N' := by exact_mod_cast hi'.le
                          have hgap : 2 * (N' : ℝ) / logLog x + 1 / logLog x ≤ 8 / 100 / K := by
                            rw [← add_div, div_le_div_iff₀ hT (by linarith)]
                            nlinarith
                          rcases eq_or_ne (↑c) (↑c') with hcc | hcc
                          · subst hcc
                            rcases lt_or_gt_of_ne (show i ≠ i' by omega) with h | h
                            · left
                              have : (i : ℝ) + 1 ≤ i' := by exact_mod_cast h
                              have : (i : ℝ) * (2 / logLog x) + 1 / logLog x ≤ i' * (2 / logLog x) := by
                                rw [mul_div_assoc', mul_div_assoc', ← add_div, div_le_div_iff_of_pos_right hT]
                                linarith
                              linarith
                            · right
                              have : (i' : ℝ) + 1 ≤ i := by exact_mod_cast h
                              have : (i' : ℝ) * (2 / logLog x) + 1 / logLog x ≤ i * (2 / logLog x) := by
                                rw [mul_div_assoc', mul_div_assoc', ← add_div, div_le_div_iff_of_pos_right hT]
                                linarith
                              linarith
                          · have hiT : (i : ℝ) * (2 / logLog x) ≤ 2 * N' / logLog x := by
                              rw [mul_div_assoc']
                              exact div_le_div_of_nonneg_right (by linarith) hT.le
                            have hiT' : (i' : ℝ) * (2 / logLog x) ≤ 2 * N' / logLog x := by
                              rw [mul_div_assoc']
                              exact div_le_div_of_nonneg_right (by linarith) hT.le
                            have hi0 : 0 ≤ i * (2 / logLog x) := by positivity
                            have hi0' : 0 ≤ i' * (2 / logLog x) := by positivity
                            rcases lt_or_gt_of_ne hcc with h | h
                            · left
                              have := mul_le_mul_of_nonneg_right (show (↑c : ℝ) + 1 ≤ ↑c' by exact_mod_cast h) (show (0 : ℝ) ≤ 8 / 100 / K by positivity)
                              linarith
                            · right
                              have := mul_le_mul_of_nonneg_right (show (↑c' : ℝ) + 1 ≤ ↑c by exact_mod_cast h) (show (0 : ℝ) ≤ 8 / 100 / K by positivity)
                              linarith with h | h
                      · exact band_disjoint hL h
                      · exact (band_disjoint hL h).symm
                  have hβ : ∀ n, (βb n : ℂ) ≠ 0 → mu < n ∧ (n : ℝ) ≤ 2 * mu ∧
                      (∀ p ∈ n.primeFactors, Real.exp (Real.log x ^ (28 / 100 : ℝ)) ≤ p) ∧
                      ‖(βb n : ℂ)‖ ≤ Real.log x ^ (3 : ℝ) := by
                    intro n hn
                    have hnI : n ∈ Ioc ⌊mu⌋₊ ⌊mu * (1 + δ)⌋₊ := by
                      by_contra h
                      exact hn (by simp only [hβb, h, ↓reduceIte, Complex.ofReal_zero])
                    have hβn : βb n = βc n := by grind
                    rw [hβn] at hn ⊢
                    have hne : βc n ≠ 0 := fun h => hn (by rw [h, Complex.ofReal_zero])
                    obtain ⟨hpf, h0, h3⟩ := hβc n hne
                    obtain ⟨hn1, hn2⟩ := mem_Ioc.1 hnI
                    have hn2' : (n : ℝ) ≤ mu * (1 + δ) := (Nat.le_floor_iff' (by omega)).1 hn2
                    refine ⟨(Nat.floor_lt (by linarith)).1 hn1, by nlinarith, hpf, ?_⟩
                    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h0]
                    exact h3
                  have hb := hbox _ _
                    lam mu lam (lam * (1 + δ)) j _ hwin (fun i i' h =>
                      show distExponent K x S i + 4 / 100 / K ≤ distExponent K x S i' by
                          have hK := hE.one_le_K
                          have hT := hE.logLog_pos
                          have hlay := hE.layout
                          unfold distExponent inertExponent
                          have hK' : (1 : ℝ) ≤ K := by exact_mod_cast hK
                          have hd : ∀ i, distIndex S i < Erdos408.inertPerCluster K CN x := by grind [mem_clusterSets, distIndex_mem]
                          have hiT : distIndex S i * (2 / logLog x) ≤ 4 / 100 / K := by
                            have : (distIndex S i : ℝ) ≤ Erdos408.inertPerCluster K CN x := by exact_mod_cast (hd i).le
                            rw [mul_div_assoc', div_le_div_iff₀ hT (by linarith)]
                            nlinarith
                          have hi0 : 0 ≤ distIndex S i' * (2 / logLog x) := by positivity
                          have := mul_le_mul_of_nonneg_right (show (i : ℕ) + 1 ≤ ((i' : ℕ) : ℝ) by exact_mod_cast Fin.lt_def.1 h) (show (0 : ℝ) ≤ 8 / 100 / K by positivity)
                          grind) (show ∀ h, ‖((clampOne (monoRest q cw K x u v B S h / 𝒩) : ℝ) : ℂ)‖ ≤ 1 from fun h => by
                          rw [Complex.norm_real, Real.norm_eq_abs]; exact abs_clampOne_le _) (show ∀ i h, ∀ p ∈ band x (distExponent K x S i), ((clampOne (monoRest q cw K x u v B S (p * h) / 𝒩) : ℝ) : ℂ) = (clampOne (monoRest q cw K x u v B S h / 𝒩) : ℝ) by
                        intro i h p hp
                        rw [monoRest_prime_mul u v B hS hdisj i hp (hE.small _ (hwin i).2 p hp) h]) hlam hmu (by grind) h2
                    le_rfl (by nlinarith) hj1 hj2 hβ
                  calc _ = ‖((∑ m ∈ Ioc ⌊lam⌋₊ ⌊lam * (1 + δ)⌋₊, ∑ n ∈ Icc ⌈mu⌉₊ ⌊2 * mu⌋₊,
                          primeProxyDiff x γ j m * βb n *
                            clampOne (monoRest q cw K x u v B S (m * n - 1) / 𝒩) *
                            markedWeight Finset.univ q (fun i => band x (distExponent K x S i)) (m * n - 1) :
                              ℝ) : ℂ)‖ := by rw [Complex.norm_real, Real.norm_eq_abs]
                    _ ≤ _ := by
                        push_cast
                        exact hb) S hS) hE.norm_pos.le
          _ = _ := by rw [sum_const, nsmul_eq_mul]; ring).trans ?_) (abs_nonneg _) hM00
    have := hE.norm_pos
    gcongr
  · -- the cutoff variation
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun m hm => ?_)
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun n hn => ?_)
    obtain ⟨hm1, hm2⟩ := mem_Ioc.1 hm
    obtain ⟨hn1, hn2⟩ := mem_Ioc.1 hn
    have hlm : lam < m := (Nat.floor_lt (by linarith)).1 hm1
    have hmn : mu < n := (Nat.floor_lt (by linarith)).1 hn1
    have hfr := abs_cutoff_freeze_le hΦ hx0 hκ (by linarith) (by linarith) hδ0 hδ1 hlm ((Nat.le_floor_iff' (by
          omega)).1 hm2) hmn
      ((Nat.le_floor_iff' (by
            omega)).1 hn2)
    have hβ0 := (hββ n).1
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hβ0]
    split_ifs at hfr ⊢ with hX
    · -- the box point has `mn - 1 ∈ [1, x²]`
      have hm2 : 2 ≤ m := by
        have : (1 : ℝ) < m := by linarith
        exact_mod_cast this
      have hn2 : 2 ≤ n := by
        have : (1 : ℝ) < n := by linarith
        exact_mod_cast this
      have hmn4 : 4 ≤ m * n := Nat.mul_le_mul hm2 hn2
      have hEb : |E (m * n - 1)| ≤ SE := by
        refine hSE _ (by omega) ?_
        rw [Nat.cast_sub (by omega)]
        push_cast
        linarith
      have hτ : 0 ≤ M 1 * logLog x ^ (CΦ * 1) * ((3 * δ * (κ * x + 1) + 1) / x) :=
        by grind
      calc _ ≤ M 1 * logLog x ^ (CΦ * 1) * ((3 * δ * (κ * x + 1) + 1) / x) * SE * 1 *
              β n := by
            gcongr
            · exact hα m
            grind
        _ = _ := by ring
    · have : |Φ (((m * n : ℕ) - 1) / x) - Φ (lam * mu / x)| = 0 :=
        by grind
      rw [this]
      simp

/-! ### Summing over the boxes -/

/-- The cutoff variations of all boxes, regrouped: at most `τ S_E X ∑_n β(n)/n`. -/
theorem sum_cells_variation_le (A) (lam : ℕ → ℝ) (hmono : ∀ a, lam a ≤ lam (a + 1))
    {τ SE X } (hτ : 0 ≤ τ) (hSE : 0 ≤ SE) (hX : 0 ≤ X) (β : ℕ → ℝ)
    (hβ : ∀ n, 0 ≤ β n) :
    ∑ a ∈ range A, ∑ b ∈ range A, ∑ m ∈ Ioc ⌊lam a⌋₊ ⌊lam (a + 1)⌋₊,
        ∑ n ∈ Ioc ⌊lam b⌋₊ ⌊lam (b + 1)⌋₊, (if (m * n : ℝ) ≤ X then τ else 0) * SE * β n ≤
      τ * SE * X * ∑ n ∈ Ioc ⌊lam 0⌋₊ ⌊lam A⌋₊, β n / n := by
  rw [show ∑ a ∈ range A, ∑ b ∈ range A, ∑ m ∈ Ioc ⌊lam a⌋₊ ⌊lam (a + 1)⌋₊, ∑ n ∈ Ioc ⌊lam b⌋₊ ⌊lam (b + 1)⌋₊, (if (m * n : ℝ) ≤ X then τ else 0) * SE * β n = ∑ m ∈ Ioc ⌊lam 0⌋₊ ⌊lam A⌋₊, ∑ n ∈ Ioc ⌊lam 0⌋₊ ⌊lam A⌋₊, (if (m * n : ℝ) ≤ X then τ else 0) * SE * β n by
      rw [← sum_cells_eq _ lam hmono A]
      refine sum_congr rfl fun a _ => ?_
      rw [sum_comm]
      refine sum_congr rfl fun m _ => ?_
      exact sum_cells_eq _ lam hmono A, sum_comm, mul_sum]
  refine sum_le_sum fun n hn => ?_
  have hn1 : 1 ≤ n := by grind
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have hcount : ∑ m ∈ Ioc ⌊lam 0⌋₊ ⌊lam A⌋₊, (if (m * n : ℝ) ≤ X then (1 : ℝ) else 0) ≤ X / n := by
    rw [sum_ite, sum_const_zero, add_zero, sum_const, nsmul_one]
    have hsub : (Ioc ⌊lam 0⌋₊ ⌊lam A⌋₊).filter (fun m : ℕ => (m * n : ℝ) ≤ X) ⊆
        Icc 1 ⌊X / n⌋₊ := by
      intro m hm
      obtain ⟨hmI, hmX⟩ := mem_filter.1 hm
      have hm1 : 1 ≤ m := by grind
      refine mem_Icc.2 ⟨hm1, Nat.le_floor ?_⟩
      rw [le_div_iff₀ hn0]; exact hmX
    calc (((Ioc ⌊lam 0⌋₊ ⌊lam A⌋₊).filter (fun m : ℕ => (m * n : ℝ) ≤ X)).card : ℝ)
        ≤ (Icc 1 ⌊X / n⌋₊).card := by exact_mod_cast card_le_card hsub
      _ = ⌊X / n⌋₊ := by simp
      _ ≤ _ := Nat.floor_le (by positivity)
  calc _
      = τ * SE * β n * ∑ m ∈ Ioc ⌊lam 0⌋₊ ⌊lam A⌋₊, if m * n ≤ X then 1 else 0 := by
        rw [mul_sum]
        simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hcount (by
        have := hβ n; positivity)
    _ = τ * SE * X * (β n / n) := by ring

section
variable (x γ δ : ℝ) (a : ℕ)

/-- The grid `λ_a = x^γ (1 + δ)^a`. -/
noncomputable def gridPt  := x ^ γ * (1 + δ) ^ a

theorem gridPt_succ : gridPt x γ δ (a + 1) = gridPt x γ δ a * (1 + δ) := by
  unfold gridPt; ring

end

theorem gridPt_mono {x γ δ } (hx : 0 ≤ x ^ γ) (hδ : 0 ≤ δ) (a) :
    gridPt x γ δ a ≤ gridPt x γ δ (a + 1) := by
  rw [gridPt_succ]
  have : 0 ≤ gridPt x γ δ a := by unfold gridPt; positivity
  nlinarith

/-- One telescoping step of E4. -/
theorem abs_single_step_le {q cw : ℝ} {K } {CN c Ch Cj κ CΦ C₂ x 𝒩 SE δ : ℝ}
    {M } {Φ } {k : ℕ} {u v } {B : (Fin k → ℕ) → ℝ}
    (hE : EndpointData q cw K CN x u v B 𝒩) (hbox : BoxBound q K c Ch Cj κ C₂ x)
    (hC₂ : 0 ≤ C₂) (hΦ : IsCutoff κ CΦ M x Φ) (hκ : 1 < κ) (hx : 1 < x) (hxκ : κ ≤ x)
    (hxγ : 1 ≤ x ^ presieveExponent c Ch x) (hsq : 4 * (κ * x + 1) ≤ x ^ 2)
    (hSE0 : 0 ≤ SE)
    (hSE : ∀ h : ℕ, 1 ≤ h → (h : ℝ) ≤ x ^ 2 → |endpoint q cw K CN x u v B h| ≤ SE)
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) {A }
    (hA : ⌊κ * x + 1⌋₊ ≤ gridPt x (presieveExponent c Ch x) δ A) {j : ℕ} (hj1 : 1 ≤ j)
    (hj2 : j ≤ Cj * logLogLog x + 1)
    (hα : ∀ m, |primeProxyDiff x (presieveExponent c Ch x) j m| ≤ 1)
    (hαs : ∀ m : ℕ, m ≤ x ^ presieveExponent c Ch x →
      primeProxyDiff x (presieveExponent c Ch x) j m = 0)
    {r } (hr : 1 ≤ r) (V : Fin r → ℕ → ℝ)
    (hV : ∀ i, FactorWeight x (presieveExponent c Ch x) j (V i)) :
    |∑ m₀ ∈ Icc 1 ⌊κ * x + 1⌋₊, ∑ m' ∈ Fintype.piFinset (fun _ : Fin r => Icc 1 ⌊κ * x + 1⌋₊),
        cutPsi Φ (endpoint q cw K CN x u v B) x (m₀ * ∏ i, m' i) *
          primeProxyDiff x (presieveExponent c Ch x) j m₀ * ∏ i, V i (m' i)| ≤
      M 0 * SE * (⌊κ * x + 1⌋₊ / Real.log x ^ (3 : ℝ)) *
          ∏ i, ∑ m ∈ Icc 1 ⌊κ * x + 1⌋₊, V i m * cmul (fun p => proxyLoc x j p * r / p) m +
        A ^ 2 * (M 0 * ((clusterSets K (inertPerCluster K CN x)).card * 𝒩 *
          (C₂ * (κ * x) * Real.log x ^ (-12 : ℝ)))) +
        M 1 * logLog x ^ (CΦ * 1) * ((3 * δ * (κ * x + 1) + 1) / x) * SE *
          (4 * (κ * x + 1)) *
          ∏ i, ∑ m ∈ Icc 1 ⌊κ * x + 1⌋₊, V i m * cmul (fun p => p ⁻¹) m := by
  set γ := presieveExponent c Ch x
  set N := ⌊κ * x + 1⌋₊
  set E := endpoint q cw K CN x u v B
  set α := primeProxyDiff x γ j
  set L := Real.log x
  have hx0 : 0 < x := by linarith
  have hκ0 : 0 < κ := by linarith
  have hL0 : 0 < L := Real.log_pos hx
  have hL3 : 0 < L ^ (3 : ℝ) := by positivity
  have hκx : κ * x ≤ x ^ 2 := by nlinarith
  have hΨ0 : ∀ h, N < h → cutPsi Φ E x h = 0 := fun h hh => cutPsi_eq_zero hΦ hx0 hκ0 hh
  have hΨ := abs_cutPsi_le  hΦ hx0 hκ0 hκx hxκ hSE0 hSE
  have hV0 : ∀ i m, 0 ≤ V i m := fun i => (hV i).nonneg
  set β := tupleWeight (Icc 1 N) V with hβdef
  have hβ0 : ∀ n, 0 ≤ β n := fun n => sum_nonneg fun _ _ => prod_nonneg fun _ _ => hV0 _ _
  set βc : ℕ → ℝ := fun n => if β n ≤ L ^ (3 : ℝ) then β n else 0 with hβcdef
  set βt : ℕ → ℝ := fun n => β n - βc n with hβtdef
  -- regroup and split off the clipped tail
  rw [sum_tuple_eq_sum_fiber hr _ hΨ0, show ∑ m₀ ∈ Icc 1 N, ∑ n ∈ Icc 1 N, cutPsi Φ E x (m₀ * n) * α m₀ * β n = ∑ m₀ ∈ Icc 1 N, ∑ n ∈ Icc 1 N, cutPsi Φ E x (m₀ * n) * α m₀ * βc n + ∑ m₀ ∈ Icc 1 N, ∑ n ∈ Icc 1 N, cutPsi Φ E x (m₀ * n) * α m₀ * βt n by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun m₀ _ => ?_
      rw [← sum_add_distrib]
      grind, add_comm, add_assoc]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · -- the clipped tail, by the mean square of the companion
    have hβz : β 0 = 0 := by
      refine sum_eq_zero fun m hm => ?_
      exfalso
      obtain ⟨hmS, hprod⟩ := mem_filter.1 hm
      exact (Finset.prod_ne_zero_iff.2 fun i _ => by
            grind) hprod
    refine (abs_sum_tail_le (M := N) (cutPsi Φ E x) α βt β
          (fun n => dampedWeight x j n * cmul (fun _ => (r : ℝ)) n) hL3 hΨ0 hΨ hα (by
              intro n
              simp only [hβtdef, hβcdef]
              split_ifs with h
              · rw [sub_self]
                exact ⟨le_rfl, div_nonneg (mul_nonneg (hβ0 n) (mul_nonneg (dampedWeight_nonneg x j n) (cmul_nonneg (fun _ _ => Nat.cast_nonneg r) n))) hL3.le⟩
              · push Not at h
                rw [sub_zero]
                have hn : n ≠ 0 := by
                  grind
                have hle := (show ∀ n, n ≠ 0 → β n ≤ dampedWeight x j n * cmul (fun _ => (r : ℝ)) n from fun n hn => show tupleWeight (Finset.Icc 1 N) V n ≤ dampedWeight x j n * cmul (fun _ => (r : ℝ)) n by
                    unfold tupleWeight
                    have hsub : (Fintype.piFinset (fun _ => (Finset.Icc 1 N))).filter (fun m => ∏ k, m k = n) ⊆
                        factorizationTuples r n := by
                      intro m hm
                      obtain ⟨hmS, hprod⟩ := mem_filter.1 hm
                      refine mem_filter.2 ⟨Fintype.mem_piFinset.2 fun k => Nat.mem_divisors.2
                        ⟨hprod ▸ Finset.dvd_prod_of_mem _ (mem_univ k), hn⟩, hprod⟩
                    calc _
                        ≤ _ := sum_le_sum (by
                                intro m hm
                                obtain ⟨hmS, hprod⟩ := mem_filter.1 hm
                                calc _ ≤ _ :=
                                      prod_le_prod₀ (fun k _ => hV0 _ _) fun k _ => (fun i m hm => (hV i).le_damped m hm) k _ ((show ∀ k, 1 ≤ m k by grind) k)
                                  _ = dampedWeight x j n := by
                                      rw [← hprod, dampedWeight_eq_cmul x j (prod_ne_zero_iff.2 fun k _ => by
                                        grind), map_prod]
                                      exact prod_congr rfl fun k _ => dampedWeight_eq_cmul x j (n := m k) (by
                                        grind))
                      _ = dampedWeight x j n *
                            ((Fintype.piFinset (fun _ => (Finset.Icc 1 N))).filter (fun m => ∏ k, m k = n)).card := by
                          rw [sum_const, nsmul_eq_mul, mul_comm]
                      _ ≤ _ := by
                          have := dampedWeight_nonneg x j n
                          gcongr
                      _ ≤ _ :=
                          mul_le_mul_of_nonneg_left (card_factorizationTuples_le r hn)
                            (dampedWeight_nonneg x j n)) n hn
                refine ⟨hβ0 n, ?_⟩
                rw [le_div_iff₀ hL3]
                nlinarith)).trans ?_
    rw [show ∑ n ∈ Icc 1 N, β n * (dampedWeight x j n * cmul (fun _ => (r : ℝ)) n) / n = ∑ n ∈ Icc 1 N, β n * cmul (fun p => proxyLoc x j p * r / p) n by
        refine sum_congr rfl fun n hn => ?_
        have hn0 : n ≠ 0 := by grind
        rw [dampedWeight_eq_cmul x j hn0, ← cmul_mul_loc, mul_div_assoc, cmul_div hn0]]
    have hprod := sum_tupleWeight_mul_le (Icc 1 N) hV0
      (l := fun p => proxyLoc x j p * r / p) (fun p _ => by
        have := proxyLoc_nonneg x j p; positivity) (Icc 1 N)
    have hS : 0 ≤ M 0 * SE * (N / L ^ (3 : ℝ)) := by
      have := (abs_nonneg _).trans (hΨ 0)
      positivity
    gcongr
  · -- the clipped part, box by box
    have hβc : ∀ n, βc n ≠ 0 →
        (∀ p ∈ n.primeFactors, Real.exp (Real.log x ^ (28 / 100 : ℝ)) ≤ p) ∧
        0 ≤ βc n ∧ βc n ≤ Real.log x ^ (3 : ℝ) := by
      intro n hn
      simp only [hβcdef] at hn ⊢
      split_ifs at hn ⊢ with h
      · exact ⟨(tupleWeight_support hr hV hn).2, hβ0 n, h⟩
      grind
    refine (show |∑ m₀ ∈ Icc 1 ⌊κ * x + 1⌋₊, ∑ n ∈ Icc 1 ⌊κ * x + 1⌋₊, cutPsi Φ (endpoint q cw K CN x u v B) x (m₀ * n) * primeProxyDiff x (presieveExponent c Ch x) j m₀ * βc n| ≤ (A : ℝ) ^ 2 * (M 0 * ((clusterSets K (inertPerCluster K CN x)).card * 𝒩 * (C₂ * (κ * x) * Real.log x ^ (-12 : ℝ)))) + M 1 * logLog x ^ (CΦ * 1) * ((3 * δ * (κ * x + 1) + 1) / x) * SE * (4 * (κ * x + 1)) * ∑ n ∈ Ioc ⌊gridPt x (presieveExponent c Ch x) δ 0⌋₊ ⌊gridPt x (presieveExponent c Ch x) δ A⌋₊, β n / n by
        have hββ : ∀ n, 0 ≤ βc n ∧ βc n ≤ β n := (by grind)
        have hβs : ∀ n : ℕ, (n : ℝ) ≤ x ^ presieveExponent c Ch x → βc n = 0 := (by
              intro n hn
              have : β n = 0 := by
                by_contra h
                have := (tupleWeight_support hr hV h).1
                linarith
              grind)
        set γ := presieveExponent c Ch x
        set N := ⌊κ * x + 1⌋₊
        set E := endpoint q cw K CN x u v B
        set α := primeProxyDiff x γ j
        set lam := gridPt x γ δ
        have hx0 : 0 < x := by linarith
        have hκ0 : 0 < κ := by linarith
        have hΨ0 : ∀ h, N < h → cutPsi Φ E x h = 0 := fun h hh => cutPsi_eq_zero hΦ hx0 hκ0 hh
        have hmono : ∀ a, lam a ≤ lam _ := gridPt_mono (by linarith) hδ0
        have hlam0 : 0 ≤ lam 0 := by simp only [lam, gridPt]; positivity
        have hlam00 : lam 0 = x ^ γ := by simp [lam, gridPt]
        have hlamγ : ∀ a, x ^ γ ≤ lam a := fun a => by
          simp only [lam, gridPt]
          exact le_mul_of_one_le_right (by linarith) (one_le_pow₀ (by linarith))
        rw [show ∑ m₀ ∈ Icc 1 N, ∑ n ∈ Icc 1 N, cutPsi Φ E x (m₀ * n) * α m₀ * βc n = ∑ a ∈ range A, ∑ b ∈ range A, ∑ m₀ ∈ Ioc ⌊lam a⌋₊ ⌊lam (a + 1)⌋₊, ∑ n ∈ Ioc ⌊lam b⌋₊ ⌊lam (b + 1)⌋₊, cutPsi Φ E x (m₀ * n) * α m₀ * βc n by
            rw [sum_Icc_eq_sum_cells _ lam hmono hlam0 hA (fun m hm1 hm => ?_) (fun m hm => ?_)]
            · refine sum_congr rfl fun a _ => ?_
              rw [sum_congr rfl (by
                  intro m₀ hm₀
                  exact sum_Icc_eq_sum_cells _ lam hmono hlam0 hA
                    (fun n _ hn => by grind)
                    (fun n hn => by rw [hΨ0 _ (lt_of_lt_of_le hn (Nat.le_mul_of_pos_left n (by grind))),
                      zero_mul, zero_mul]))]
              exact sum_comm
            · rw [hlam00] at hm
              exact sum_eq_zero fun n _ => by grind
            · exact sum_eq_zero fun n hn => by
                have := (mem_Icc.1 hn).1
                rw [hΨ0 _ (lt_of_lt_of_le hm (Nat.le_mul_of_pos_right m this)), zero_mul, zero_mul]]
        have hbox_le : ∀ a b, |∑ m₀ ∈ Ioc ⌊lam a⌋₊ ⌊lam (a + 1)⌋₊, ∑ n ∈ Ioc ⌊lam b⌋₊ ⌊lam (b + 1)⌋₊,
            cutPsi Φ E x (m₀ * n) * α m₀ * βc n| ≤
            M 0 * ((clusterSets K (inertPerCluster K CN x)).card * 𝒩 *
              (C₂ * (κ * x) * Real.log x ^ (-12 : ℝ))) +
            ∑ m ∈ Ioc ⌊lam a⌋₊ ⌊lam (a + 1)⌋₊, ∑ n ∈ Ioc ⌊lam b⌋₊ ⌊lam (b + 1)⌋₊,
              (if (m * n : ℝ) ≤ 4 * (κ * x + 1) then
                M 1 * logLog x ^ (CΦ * 1) * ((3 * δ * (κ * x + 1) + 1) / x) else 0) * SE * β n := by
          intro a b
          have h := abs_box_term_le hE hbox hC₂ hΦ hκ hx hxγ hsq hSE0 hSE hδ0 hδ1 (hlamγ a) (hlamγ b)
            hj1 hj2 hα β βc hβc hββ
          simp only [lam, gridPt_succ] at h ⊢
          exact h
        have hτ : 0 ≤ M 1 * logLog x ^ (CΦ * 1) * ((3 * δ * (κ * x + 1) + 1) / x) :=
          mul_nonneg (by
            have := cutoff_deriv_bound_nonneg hΦ 1; grind) (by positivity)
        have hvar := sum_cells_variation_le (X := 4 * (κ * x + 1)) A lam hmono hτ hSE0
          (by positivity) β hβ0
        calc _ ≤ _ :=
              (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun a _ => abs_sum_le_sum_abs _ _)
          _ ≤ _ :=
              sum_le_sum fun a _ => sum_le_sum fun b _ => hbox_le a b
          _ = A ^ 2 * (M 0 * ((clusterSets K (inertPerCluster K CN x)).card * 𝒩 *
                (C₂ * (κ * x) * Real.log x ^ (-12 : ℝ)))) +
              ∑ a ∈ range A, ∑ b ∈ range A, ∑ m ∈ Ioc ⌊lam a⌋₊ ⌊lam _⌋₊,
                ∑ n ∈ Ioc ⌊lam b⌋₊ ⌊lam _⌋₊,
                (if (m * n : ℝ) ≤ 4 * (κ * x + 1) then
                  M 1 * logLog x ^ (CΦ * 1) * ((3 * δ * (κ * x + 1) + 1) / x) else 0) * SE * β n := by
              simp only [sum_add_distrib, sum_const, card_range, nsmul_eq_mul]
              ring
          _ ≤ _ := by
              gcongr).trans (add_le_add le_rfl ?_)
    refine mul_le_mul_of_nonneg_left ?_ (by
        have := cutoff_deriv_bound_nonneg hΦ 1
        push_cast at this
        positivity)
    rw [show ∑ n ∈ Ioc ⌊gridPt x γ δ 0⌋₊ ⌊gridPt x γ δ A⌋₊, β n / n = ∑ n ∈ Ioc ⌊gridPt x γ δ 0⌋₊ ⌊gridPt x γ δ A⌋₊, β n * cmul (fun p => p⁻¹) n by
        refine sum_congr rfl fun n hn => ?_
        rw [cmul_inv (by grind), div_eq_mul_inv]]
    exact sum_tupleWeight_mul_le (Icc 1 N) hV0 (l := fun p => p⁻¹)
      (fun p _ => by positivity) _
