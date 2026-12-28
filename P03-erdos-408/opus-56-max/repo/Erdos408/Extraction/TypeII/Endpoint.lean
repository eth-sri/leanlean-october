module

public import Erdos408.Extraction.TypeII.Bands

/-!
# Expanding the endpoint into monomials

Write `y_{c,i} = c_w w_{c,i}` for the band weights. Each cluster factor expands as

  `1 - ∏_i (1 - y_{c,i}) = ∑_{∅ ≠ S_c} -(-c_w)^{|S_c|} ∏_{i ∈ S_c} w_{c,i}`,

so `P = ∑_S coeff(S) ∏_c ∏_{i ∈ S_c} w_{c,i}` over choices `S = (S_c)` of nonempty sets
of bands, one per cluster. In each monomial the least band `i_c ∈ S_c` of each cluster is
distinguished. The product of the `K` distinguished weights is the marked weight of
`OneSidedTypeII`, and the rest, with `f_𝔟 - C_𝔟`, is the remainder `R_S`:

  `P (f_𝔟 - C_𝔟) = ∑_S 𝒲_S · R_S`,  `R_S = coeff(S) ∏_c ∏_{i ∈ S_c, i ≠ i_c} w_{c,i} (f_𝔟 - C_𝔟)`.

`R_S` is invariant under the primes of the distinguished bands, since the bands are disjoint
and the slot primes are large.
-/

@[expose] public section

namespace Erdos408.TypeII

open Finset

/-- The choices of a nonempty set of bands in each of `K` clusters of `N'` bands. -/
def clusterSets (K N' : ℕ) : Finset (Fin K → Finset ℕ) :=
  Fintype.piFinset fun _ => (range N').powerset.erase ∅

theorem mem_clusterSets {K N' } {S } :
    S ∈ clusterSets K N' ↔ ∀ c, (S c).Nonempty ∧ S c ⊆ range N' := by
  simp only [clusterSets, Fintype.mem_piFinset, mem_erase, mem_powerset,
    Finset.nonempty_iff_ne_empty]

/-- The distinguished (least) band of cluster `c`. -/
noncomputable def distIndex {K } (S : Fin K → Finset ℕ) (c)  :=
  if h : (S c).Nonempty then (S c).min' h else 0

/-- The exponent of the distinguished band of cluster `c`. -/
noncomputable def distExponent (K) (x) (S) (c : Fin K)  :=
  inertExponent K x c (distIndex S c)

/-- The coefficient `∏_c -(-c_w)^{|S_c|}` of a monomial. -/
noncomputable def monoCoeff (cw : ℝ) {K } (S : Fin K → Finset ℕ)  :=
  ∏ c, -(-cw) ^ (S c).card

/-- The remainder `R_S`: the coefficient, the non-distinguished band weights and the
centred slot statistic. -/
noncomputable def monoRest (q cw) (K) (x) {k } (u v)
    (B : (Fin k → ℕ) → ℝ) (S : Fin K → Finset ℕ) (h : ℕ)  :=
  monoCoeff cw S *
    (∏ c, ∏ i ∈ (S c).erase (distIndex S c), bandWeight q x (inertExponent K x c i) h) *
      (slotCount x u v B h - slotMean x u v B)

theorem distIndex_mem {K : ℕ} {S : Fin K → Finset ℕ} {c } (h : (S c).Nonempty) :
    distIndex S c ∈ S c := by
  simp only [distIndex, h, ↓reduceDIte]
  exact min'_mem _ _

/-- `1 - ∏_{i ∈ s} (1 - y_i) = ∑_{∅ ≠ t ⊆ s} -∏_{i ∈ t} (-y_i)`. -/
theorem one_sub_prod_one_sub (s) (y : ℕ → ℝ) :
    1 - ∏ i ∈ s, (1 - y i) = ∑ t ∈ s.powerset.erase ∅, -∏ i ∈ t, -y i := by
  have h := prod_one_add (f := fun i => -y i) s
  simp only [← sub_eq_add_neg] at h
  rw [h, ← add_sum_erase _ _ (empty_mem_powerset s), prod_empty, sum_neg_distrib]
  ring

/-- The monomial expansion `P (f_𝔟 - C_𝔟) = ∑_S 𝒲_S R_S`. -/
theorem endpoint_eq_sum (q cw : ℝ) (hq : q ≠ 0) (K) (CN x) {k : ℕ}
    (u v : Fin (k + 1) → ℝ) (B) (h : ℕ) :
    endpoint q cw K CN x u v B h =
      ∑ S ∈ clusterSets K (inertPerCluster K CN x),
        markedWeight Finset.univ q (fun c => band x (distExponent K x S c)) h *
          monoRest q cw K x u v B S h := by
  set N' := inertPerCluster K CN x
  set w : ℕ → ℕ → ℝ := fun c i => bandWeight q x (inertExponent K x c i) h with hw
  unfold endpoint
  rw [show inertPoly q cw K CN x h = ∏ c : Fin K, ∑ t ∈ (range N').powerset.erase ∅, -(-cw) ^ t.card * ∏ i ∈ t, w c i by
      unfold inertPoly
      rw [← Fin.prod_univ_eq_prod_range]
      refine prod_congr rfl fun c _ => ?_
      rw [one_sub_prod_one_sub]
      refine sum_congr rfl fun t _ => ?_
      rw [show (fun i => -(cw * bandWeight q x (inertExponent K x c i) h)) =
        fun i => -cw * w c i from funext fun i => by ring, prod_mul_distrib, prod_const]
      ring, prod_univ_sum, sum_mul]
  refine sum_congr rfl fun S hS => ?_
  have hne := fun c => ((mem_clusterSets.1 hS) c).1
  have hsplit : ∀ c, ∏ i ∈ S c, w c i = w c _ *
      ∏ i ∈ (S c).erase (distIndex S c), w c i := fun c =>
    (mul_prod_erase _ _ (distIndex_mem (hne c))).symm
  rw [show ∏ c : Fin K, -(-cw) ^ (S c).card * ∏ i ∈ S c, w c i = (∏ c, -(-cw) ^ (S c).card) * ((∏ c : Fin K, w c (distIndex S c)) * ∏ c : Fin K, ∏ i ∈ (S c).erase (distIndex S c), w c i) by
      rw [prod_mul_distrib, ← prod_mul_distrib (f := fun c : Fin K => w c _)]
      grind, markedWeight_eq_prod hq]
  unfold monoRest monoCoeff distExponent
  ring

theorem card_clusterSets_le (K N') : ((clusterSets K N').card : ℝ) ≤ 2 ^ (K * N') := by
  unfold clusterSets
  rw [Fintype.card_piFinset_const, card_erase_of_mem (empty_mem_powerset _), card_powerset,
    card_range]
  push_cast
  rw [pow_mul']
  gcongr
  simp

/-- The remainder is invariant under the primes of a distinguished band. -/
theorem monoRest_prime_mul {q cw : ℝ} {K N' : ℕ} {x } {k : ℕ} (u v : Fin (k + 1) → ℝ)
    (B : (Fin k → ℕ) → ℝ) {S } (hS : S ∈ clusterSets K N')
    (hdisj : ∀ (c c' : Fin K) (i i' : ℕ), i < N' → i' < N' → c ≠ c' ∨ i ≠ i' →
      Disjoint (band x (inertExponent K x c i)) (band x (inertExponent K x c' i')))
    (c₀) {p : ℕ} (hp : p ∈ band x (distExponent K x S c₀))
    (hpu : ∀ i, (p : ℝ) ≤ x ^ u i) (h : ℕ) :
    monoRest q cw K x u v B S (p * h) = monoRest q cw K x u v B S h := by
  unfold monoRest
  rw [slotCount_prime_mul u v B (band_prime hp) hpu]
  congr 2
  refine prod_congr rfl fun c _ => prod_congr rfl fun i hi => ?_
  have hsub := ((mem_clusterSets.1 hS) c).2
  have hsub₀ := ((mem_clusterSets.1 hS) c₀).2
  refine bandWeight_prime_mul (hdisj c c₀ i _ (show i < N' by grind) (by grind [distIndex_mem, mem_clusterSets]) ?_) hp h
  grind

section

variable {K : ℕ} {x : ℝ}

/-! ### The cluster layout -/

/-- Under `2 (N' + 1) K ≤ T / 25`, the band exponents lie in `[0.11, 0.19]`. -/
theorem inertExponent_mem (hK : 1 ≤ K) {N' : ℕ} (hT : 0 < logLog x)
    (hlay : 2 * ((N' : ℝ) + 1) * K ≤ 4 / 100 * logLog x) {c i : ℕ} (hc : c < K)
    (hi : i < N') :
    11 / 100 ≤ inertExponent K x c i ∧ inertExponent K x c i ≤ 19 / 100 := by
  unfold inertExponent
  have hc' : (c : ℝ) + 1 ≤ K := by exact_mod_cast hc
  have hi' : (i : ℝ) ≤ N' := by exact_mod_cast hi.le
  have h1 : (i : ℝ) * (2 / logLog x) ≤ 4 / 100 / K := by
    rw [mul_div_assoc', div_le_div_iff₀ hT (by linarith)]
    nlinarith
  have h2 : (c : ℝ) * (8 / 100 / K) ≤ 8 / 100 - 8 / 100 / K := by
    rw [mul_div_assoc', div_le_iff₀ (by linarith), sub_mul, div_mul_cancel₀ _ (by linarith)]
    nlinarith
  have h3 : 0 ≤ (c : ℝ) * (8 / 100 / K) := by positivity
  have h4 : 0 ≤ (i : ℝ) * (2 / logLog x) := by positivity
  grind

end

section
variable (y : ℝ)

/-! ### Clipping and the layout -/

/-- Clipping to `[-1, 1]`. -/
noncomputable def clampOne  := max (-1) (min 1 y)

theorem abs_clampOne_le : |clampOne y| ≤ 1 := by
  unfold clampOne
  grind

end

theorem clampOne_of_abs_le {y } (h : |y| ≤ 1) : clampOne y = y := by
  unfold clampOne
  grind
