module

public import Erdos408.Extraction.TypeII.Grid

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

section
open Finset

/-- The choices of a nonempty set of bands in each of `K` clusters of `N'` bands. -/
def clusterSets (K N' : ℕ) : Finset (Fin K → Finset ℕ) :=
  Fintype.piFinset fun _ => range N' |>.powerset.erase ∅

theorem mem_clusterSets {K N' : ℕ} {S : Fin K → Finset ℕ} :
    S ∈ clusterSets K N' ↔ ∀ c, (S c).Nonempty ∧ S c ⊆ range N' := by
  simp only [clusterSets, Fintype.mem_piFinset, mem_erase, mem_powerset,
    Finset.nonempty_iff_ne_empty]

/-- The distinguished (least) band of cluster `c`. -/
noncomputable def distIndex {K : ℕ} (S : Fin K → Finset ℕ) (c : Fin K) : ℕ :=
  if h : (S c).Nonempty then (S c).min' h else 0

/-- The exponent of the distinguished band of cluster `c`. -/
noncomputable def distExponent (K : ℕ) (x : ℝ) (S : Fin K → Finset ℕ) (c : Fin K) : ℝ :=
  inertExponent K x c <| distIndex S c

/-- The coefficient `∏_c -(-c_w)^{|S_c|}` of a monomial. -/
noncomputable def monoCoeff (cw : ℝ) {K : ℕ} (S : Fin K → Finset ℕ) : ℝ :=
  ∏ c, -(-cw) ^ (S c).card

/-- The remainder `R_S`: the coefficient, the non-distinguished band weights and the
centred slot statistic. -/
noncomputable def monoRest (q cw : ℝ) (K : ℕ) (x : ℝ) {k : ℕ} (u v : Fin (k + 1) → ℝ)
    (B : (Fin k → ℕ) → ℝ) (S : Fin K → Finset ℕ) (h : ℕ) : ℝ :=
  monoCoeff cw S *
    (∏ c, ∏ i ∈ S c |>.erase <| distIndex S c, bandWeight q x (inertExponent K x c i) h) *
      (slotCount x u v B h - slotMean x u v B)

theorem distIndex_mem {K : ℕ} {S : Fin K → Finset ℕ} {c : Fin K} (h : S c |>.Nonempty) :
    distIndex S c ∈ S c := by
  simp only [distIndex, h, ↓reduceDIte]
  exact min'_mem _ _

/-- `1 - ∏_{i ∈ s} (1 - y_i) = ∑_{∅ ≠ t ⊆ s} -∏_{i ∈ t} (-y_i)`. -/
theorem one_sub_prod_one_sub (s : Finset ℕ) (y : ℕ → ℝ) :
    1 - ∏ i ∈ s, (1 - y i) = ∑ t ∈ s.powerset.erase ∅, -∏ i ∈ t, (-y i) := by
  have h := prod_one_add (f := fun i => -y i) s
  simp only [← sub_eq_add_neg] at h
  simp [*]

/-- The monomial expansion `P (f_𝔟 - C_𝔟) = ∑_S 𝒲_S R_S`. -/
theorem endpoint_eq_sum (q cw : ℝ) (hq : q ≠ 0) (K : ℕ) (CN x : ℝ) {k : ℕ}
    (u v : Fin (k + 1) → ℝ) (B : (Fin k → ℕ) → ℝ) (h : ℕ) :
    endpoint q cw K CN x u v B h =
      ∑ S ∈ clusterSets K <| inertPerCluster K CN x,
        markedWeight Finset.univ q (fun c => band x <| distExponent K x S c) h *
          monoRest q cw K x u v B S h := by
  set N' := inertPerCluster K CN x
  set w : ℕ → ℕ → ℝ := fun c i => bandWeight q x (inertExponent K x c i) h with hw
  have hP : inertPoly q cw K CN x h = ∏ c : Fin K, ∑ t ∈ range N' |>.powerset.erase ∅,
      -(-cw) ^ t.card * ∏ i ∈ t, w c i := by
    unfold inertPoly
    rw [← Fin.prod_univ_eq_prod_range]
    refine prod_congr rfl fun c _ => ?_
    rw [one_sub_prod_one_sub]
    refine sum_congr rfl fun t _ => ?_
    rw [show (fun i => -(cw * bandWeight q x (inertExponent K x c i) h)) =
      fun i => -cw * w c i from funext fun i => by simp [hw],
      prod_mul_distrib, prod_const]
    ring
  unfold endpoint
  rw [hP, prod_univ_sum, sum_mul]
  refine sum_congr rfl fun S hS => ?_
  have hne := fun c => mem_clusterSets.1 hS c |>.1
  have hprod : (∏ c : Fin K, -(-cw) ^ (S c).card * ∏ i ∈ S c, w c i) =
      (∏ c, -(-cw) ^ (S c).card) * ((∏ c : Fin K, w c (distIndex S c)) *
        ∏ c : Fin K, ∏ i ∈ S c |>.erase <| distIndex S c, w c i) := by
    rw [prod_mul_distrib, ← prod_mul_distrib (f := fun c : Fin K => w c <| distIndex S c)]
    congr 1
    exact prod_congr rfl fun c _ => (fun c =>
      mul_prod_erase _ _ (distIndex_mem <| hne c) |>.symm) c
  rw [hprod, markedWeight_eq_prod hq]
  unfold monoRest monoCoeff distExponent
  ring

theorem card_clusterSets_le (K N' : ℕ) : (clusterSets K N' |>.card : ℝ) ≤ 2 ^ (K * N') := by
  unfold clusterSets
  rw [Fintype.card_piFinset_const, card_erase_of_mem <| empty_mem_powerset _, card_powerset,
    card_range]
  push_cast
  rw [pow_mul']
  gcongr
  exact_mod_cast Nat.sub_le _ _

section
variable {q cw : ℝ} (hq : 0 < q) (hq₁ : q < 1) (hcw : 0 ≤ cw) (hcw₁ : cw ≤ 1) {K N' : ℕ} {x : ℝ}
  {k : ℕ} (u v : Fin (k + 1) → ℝ) (B : (Fin k → ℕ) → ℝ) {S : Fin K → Finset ℕ}
  (hS : S ∈ clusterSets K N')
include hS

include hq hq₁ hcw hcw₁ in
/-- The remainder is at most `(2/(1-q))^{K N'} |f_𝔟 - C_𝔟|` when every band has harmonic mass
at least `1/2`. -/
theorem abs_monoRest_le
    (hV : ∀ (c : Fin K) i, i < N' → 1 / 2 ≤ harmonicMass (band x <| inertExponent K x c i))
    (h : ℕ) :
    |monoRest q cw K x u v B S h| ≤
      (2 / (1 - q)) ^ (K * N') * |slotCount x u v B h - slotMean x u v B| := by
  have hC1 : (1 : ℝ) ≤ 2 / (1 - q) := by rw [le_div_iff₀ <| by linarith]; linarith
  have hcoeff : |monoCoeff cw S| ≤ 1 := by
    unfold monoCoeff
    rw [abs_prod]
    refine prod_le_one₀ (fun _ _ => abs_nonneg _) fun c _ => ?_
    rw [abs_neg, abs_pow, abs_neg, abs_of_nonneg hcw]
    exact pow_le_one₀ hcw hcw₁
  have hw : ∀ (c : Fin K) i, i < N' → 0 ≤ bandWeight q x (inertExponent K x c i) h ∧
      bandWeight q x (inertExponent K x c i) h ≤ 2 / (1 - q) := by
    intro c i hi
    refine ⟨bandWeight_nonneg hq _ _ _,
      bandWeight_le hq hq₁ _ _ _ (by linarith [hV c i hi]) |>.trans ?_⟩
    rw [div_le_div_iff₀ (by nlinarith [hV c i hi]) <| by linarith]
    nlinarith [hV c i hi]
  have hrest0 : 0 ≤ ∏ c, ∏ i ∈ S c |>.erase <| distIndex S c,
      bandWeight q x (inertExponent K x c i) h :=
    prod_nonneg fun c _ => prod_nonneg fun i _ => bandWeight_nonneg hq _ _ _
  have hrest : ∏ c, ∏ i ∈ S c |>.erase <| distIndex S c,
      bandWeight q x (inertExponent K x c i) h ≤ (2 / (1 - q)) ^ (K * N') := by
    rw [show (2 / (1 - q)) ^ (K * N') = ∏ _c : Fin K, (2 / (1 - q)) ^ N' by
      rw [prod_const, card_univ, Fintype.card_fin, ← pow_mul, mul_comm]]
    refine prod_le_prod₀ (fun c _ => prod_nonneg fun i _ => bandWeight_nonneg hq _ _ _)
      fun c _ => ?_
    have hsub := mem_clusterSets.1 hS c |>.2
    calc _
        ≤ _ :=
          prod_le_prod₀ (fun i _ => bandWeight_nonneg hq _ _ _) fun i hi =>
            hw c i (mem_range.1 <| hsub <| mem_of_mem_erase hi) |>.2
      _ = _ := prod_const _
      _ ≤ _ := by
          refine pow_le_pow_right₀ hC1 ?_
          exact le_trans card_erase_le <| le_of_le_of_eq (card_le_card hsub) <| card_range N'
  unfold monoRest
  rw [abs_mul, abs_mul, abs_of_nonneg hrest0]
  have h1 := mul_le_mul hcoeff hrest hrest0 zero_le_one
  rw [one_mul] at h1
  gcongr

/-- The remainder is invariant under the primes of a distinguished band. -/
theorem monoRest_prime_mul
    (hdisj : ∀ (c c' : Fin K) (i i' : ℕ), i < N' → i' < N' → c ≠ c' ∨ i ≠ i' →
      Disjoint (band x <| inertExponent K x c i) (band x <| inertExponent K x c' i'))
    (c₀ : Fin K) {p : ℕ} (hp : p ∈ band x (distExponent K x S c₀))
    (hpu : ∀ i, (p : ℝ) ≤ x ^ u i) (h : ℕ) :
    monoRest q cw K x u v B S (p * h) = monoRest q cw K x u v B S h := by
  unfold monoRest
  rw [slotCount_prime_mul u v B (band_prime hp) hpu]
  congr 2
  refine prod_congr rfl fun c _ => prod_congr rfl fun i hi => ?_
  have hsub := mem_clusterSets.1 hS c |>.2
  have hsub₀ := mem_clusterSets.1 hS c₀ |>.2
  have hi' := mem_range.1 <| hsub <| mem_of_mem_erase hi
  refine bandWeight_prime_mul (hdisj c c₀ i (distIndex S c₀) hi' (mem_range.1 <| hsub₀ <| distIndex_mem (mem_clusterSets.1 hS c₀).1) ?_) hp h
  by_cases hc : c = c₀
  · grind
  · exact Or.inl hc

end

/-! ### The cluster layout -/

section Layout
variable {K : ℕ} {x : ℝ}

variable (hK : 1 ≤ K) {N' : ℕ} (hT : 0 < logLog x)
  (hlay : 2 * ((N' : ℝ) + 1) * K ≤ 4 / 100 * logLog x)
include hK hT hlay

/-- Under `2 (N' + 1) K ≤ T / 25`, the band exponents lie in `[0.11, 0.19]`. -/
theorem inertExponent_mem {c i : ℕ} (hc : c < K)
    (hi : i < N') :
    11 / 100 ≤ inertExponent K x c i ∧ inertExponent K x c i ≤ 19 / 100 := by
  unfold inertExponent
  have hK' : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hc' : (c : ℝ) + 1 ≤ K := by exact_mod_cast hc
  have hi' : (i : ℝ) ≤ N' := by exact_mod_cast hi.le
  have h1 : (i : ℝ) * (2 / logLog x) ≤ 4 / 100 / K := by
    rw [mul_div_assoc', div_le_div_iff₀ hT <| by linarith]
    nlinarith
  have h2 : (c : ℝ) * (8 / 100 / K) ≤ 8 / 100 - 8 / 100 / K := by
    rw [mul_div_assoc', div_le_iff₀ <| by linarith, sub_mul, div_mul_cancel₀ _ <| by linarith]
    nlinarith
  have h3 : 0 ≤ (c : ℝ) * (8 / 100 / K) := by positivity
  have h4 : 0 ≤ (i : ℝ) * (2 / logLog x) := by positivity
  grind

/-- Distinct bands of the layout are separated by at least `1 / T`. -/
theorem inertExponent_sep {c c' i i' : ℕ} (hi : i < N')
    (hi' : i' < N') (hne : c ≠ c' ∨ i ≠ i') :
    inertExponent K x c i + 1 / logLog x ≤ inertExponent K x c' i' ∨
      inertExponent K x c' i' + 1 / logLog x ≤ inertExponent K x c i := by
  unfold inertExponent
  have hK' : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hiN : (i : ℝ) ≤ N' := by exact_mod_cast hi.le
  have hiN' : (i' : ℝ) ≤ N' := by exact_mod_cast hi'.le
  -- `2 N' / T + 1 / T ≤ 0.08 / K`
  have hgap : 2 * (N' : ℝ) / logLog x + 1 / logLog x ≤ 8 / 100 / K := by
    rw [← add_div, div_le_div_iff₀ hT <| by linarith]
    nlinarith
  rcases eq_or_ne c c' with hcc | hcc
  · subst hcc
    rcases lt_or_gt_of_ne <| hne.resolve_left fun h => h rfl with h | h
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
    have hi0 : 0 ≤ (i : ℝ) * (2 / logLog x) := by positivity
    have hi0' : 0 ≤ (i' : ℝ) * (2 / logLog x) := by positivity
    rcases lt_or_gt_of_ne hcc with h | h
    · left
      have hcc' : (c : ℝ) + 1 ≤ c' := by exact_mod_cast h
      have := mul_le_mul_of_nonneg_right hcc' <| show (0 : ℝ) ≤ 8 / 100 / K by positivity
      linarith
    · right
      have hcc' : (c' : ℝ) + 1 ≤ c := by exact_mod_cast h
      have := mul_le_mul_of_nonneg_right hcc' <| show (0 : ℝ) ≤ 8 / 100 / K by positivity
      linarith

/-- The distinguished exponents of distinct clusters are `0.04 / K` apart. -/
theorem distExponent_gap {S : Fin K → Finset ℕ}
    (hS : S ∈ clusterSets K N') {c c' : Fin K} (h : c < c') :
    distExponent K x S c + 4 / 100 / K ≤ distExponent K x S c' := by
  unfold distExponent inertExponent
  have hK' : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hiT : (distIndex S c : ℝ) * (2 / logLog x) ≤ 4 / 100 / K := by
    have : (distIndex S c : ℝ) ≤ N' := by exact_mod_cast (fun c =>
      mem_range.1 <| mem_clusterSets.1 hS c |>.2 <| distIndex_mem (mem_clusterSets.1 hS c).1) c |>.le
    rw [mul_div_assoc', div_le_div_iff₀ hT <| by linarith]
    nlinarith
  have hi0 : 0 ≤ (distIndex S c' : ℝ) * (2 / logLog x) := by positivity
  have hcc : ((c : ℕ) : ℝ) + 1 ≤ ((c' : ℕ) : ℝ) := by exact_mod_cast Fin.lt_def.1 h
  have := mul_le_mul_of_nonneg_right hcc <| show (0 : ℝ) ≤ 8 / 100 / K by positivity
  grind

end Layout

/-! ### Clipping and the layout -/

/-- Clipping to `[-1, 1]`. -/
noncomputable def clampOne (y : ℝ) : ℝ := max (-1) <| min 1 y

theorem abs_clampOne_le (y : ℝ) : |clampOne y| ≤ 1 := by
  unfold clampOne
  grind

theorem clampOne_of_abs_le {y : ℝ} (h : |y| ≤ 1) : clampOne y = y := by
  unfold clampOne
  grind

/-- The primes of the band with exponent `a` are at most `exp(2 L^a)`. -/
theorem band_le {x a : ℝ} {p : ℕ} (hp : p ∈ band x a) :
    (p : ℝ) ≤ Real.exp (2 * Real.log x ^ a) := by
  exact Nat.le_floor_iff (by positivity) |>.1 (mem_Icc.1 (mem_filter.1 hp).1).2

/-- The bands of the layout are pairwise disjoint. -/
theorem layout_disjoint {K : ℕ} (hK : 1 ≤ K) {N' : ℕ} {x : ℝ} (hL : 1 < Real.log x)
    (hT : 0 < logLog x) (hlay : 2 * ((N' : ℝ) + 1) * K ≤ 4 / 100 * logLog x) :
    ∀ (c c' : Fin K) (i i' : ℕ), i < N' → i' < N' → c ≠ c' ∨ i ≠ i' →
      Disjoint (band x <| inertExponent K x c i) (band x <| inertExponent K x c' i') := by
  intro c c' i i' hi hi' hne
  rcases inertExponent_sep hK hT hlay hi hi' (by
    rcases hne with h | h
    · exact Or.inl fun h' => h <| Fin.ext h'
    · exact Or.inr h) with h | h
  · exact band_disjoint hL h
  · exact band_disjoint hL h |>.symm

end

/-!
# The main term of one box

On a box `m ∈ (λ, λ(1+δ)]`, `n ∈ (μ, μ(1+δ)]` with `x/κ ≤ λμ ≤ κx`, expand the endpoint
into monomials `𝒲_S R_S`, write `R_S = 𝒩 F_S` with `F_S = clamp(R_S / 𝒩)` (exact, since
`|R_S| ≤ 𝒩` on `[1, x²]`), and apply `typeII_box` to each monomial. The distinguished bands
of a monomial satisfy the window and gap conditions by the cluster layout, and `F_S` is
invariant under their primes.
-/

section
open Finset

/-- Restricting a real sum over `[⌈μ⌉, ⌊2μ⌋]` to `(⌊μ⌋, ⌊μ(1+δ)⌋]`. -/
theorem sum_Icc_ite_Ioc_real {mu δ : ℝ} (hmu : 0 ≤ mu) (hδ : δ ≤ 1) (f : ℕ → ℝ) :
    ∑ n ∈ Icc ⌈mu⌉₊ ⌊2 * mu⌋₊, (if n ∈ Ioc ⌊mu⌋₊ ⌊mu * (1 + δ)⌋₊ then f n else 0) =
      ∑ n ∈ Ioc ⌊mu⌋₊ ⌊mu * (1 + δ)⌋₊, f n := by
  have hsub : Ioc ⌊mu⌋₊ ⌊mu * (1 + δ)⌋₊ ⊆ Icc ⌈mu⌉₊ ⌊2 * mu⌋₊ := by
    intro n hn
    obtain ⟨h1, h2⟩ := mem_Ioc.1 hn
    exact mem_Icc.2 ⟨Nat.ceil_le.2 (Nat.floor_lt hmu |>.1 h1).le, h2.trans <| Nat.floor_le_floor <| by nlinarith⟩
  rw [← sum_subset hsub fun n _ hn => by simp only [hn, ↓reduceIte]]
  exact sum_congr rfl fun n hn => by simp only [hn, ↓reduceIte]

/-- The data of the endpoint expansion at `x`: the cluster layout, the harmonic masses, small
band primes, and the bound `𝒩` for the remainders on `[1, x²]`. -/
structure EndpointData (q cw : ℝ) (K : ℕ) (CN x : ℝ) {k : ℕ} (u v : Fin (k + 1) → ℝ)
    (B : (Fin k → ℕ) → ℝ) (𝒩 : ℝ) : Prop where
  one_le_K : 1 ≤ K
  q_pos : 0 < q
  log_gt : 1 < Real.log x
  logLog_pos : 0 < logLog x
  layout : 2 * ((inertPerCluster K CN x : ℝ) + 1) * K ≤ 4 / 100 * logLog x
  small : ∀ a : ℝ, a ≤ 19 / 100 → ∀ p ∈ band x a, ∀ i, (p : ℝ) ≤ x ^ u i
  norm_pos : 0 < 𝒩
  rest_le : ∀ S ∈ clusterSets K <| inertPerCluster K CN x, ∀ h : ℕ, 1 ≤ h → (h : ℝ) ≤ x ^ 2 →
    |monoRest q cw K x u v B S h| ≤ 𝒩

/-- The main term of one box: `|∑_box P (f - C) α β| ≤ |𝒮| 𝒩 C₂ λμ L^{-12}`. -/
theorem abs_box_main_le {q cw : ℝ} {K : ℕ} {CN c Ch Cj κ C₂ x 𝒩 : ℝ} {k : ℕ}
    {u v : Fin (k + 1) → ℝ} {B : (Fin k → ℕ) → ℝ}
    (hE : EndpointData q cw K CN x u v B 𝒩) (hbox : BoxBound q K c Ch Cj κ C₂ x)
    {lam mu δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hlam : x ^ presieveExponent c Ch x ≤ lam) (hmu : x ^ presieveExponent c Ch x ≤ mu)
    (hxγ : 1 ≤ x ^ presieveExponent c Ch x) (h1 : x / κ ≤ lam * mu) (h2 : lam * mu ≤ κ * x)
    (hsq : 4 * (lam * mu) ≤ x ^ 2) {j : ℕ} (hj1 : 1 ≤ j)
    (hj2 : (j : ℝ) ≤ Cj * logLogLog x + 1) (βc : ℕ → ℝ)
    (hβc : ∀ n, βc n ≠ 0 → (∀ p ∈ n.primeFactors, Real.exp (Real.log x ^ᵣ (28 / 100)) ≤ p) ∧
      0 ≤ βc n ∧ βc n ≤ Real.log x ^ᵣ 3) :
    |∑ m ∈ Ioc ⌊lam⌋₊ ⌊lam * (1 + δ)⌋₊, ∑ n ∈ Ioc ⌊mu⌋₊ ⌊mu * (1 + δ)⌋₊,
        endpoint q cw K CN x u v B (m * n - 1) * primeProxyDiff x (presieveExponent c Ch x) j m *
          βc n| ≤
      (clusterSets K <| inertPerCluster K CN x).card * 𝒩 *
        (C₂ * (lam * mu) * Real.log x ^ᵣ (-12)) := by
  set γ := presieveExponent c Ch x
  set N' := inertPerCluster K CN x
  set 𝒮 := clusterSets K N'
  -- the companion restricted to the `n`-cell
  set βb : ℕ → ℝ := fun n => if n ∈ Ioc ⌊mu⌋₊ ⌊mu * (1 + δ)⌋₊ then βc n else 0 with hβb
  have hn_range : ∀ m ∈ Ioc ⌊lam⌋₊ ⌊lam * (1 + δ)⌋₊, ∀ n ∈ Icc ⌈mu⌉₊ ⌊2 * mu⌋₊,
      1 ≤ m * n - 1 ∧ ((m * n - 1 : ℕ) : ℝ) ≤ x ^ 2 := by
    intro m hm n hn
    obtain ⟨hm1, hm2⟩ := mem_Ioc.1 hm
    obtain ⟨hn1, hn2⟩ := mem_Icc.1 hn
    have hlm : lam < m := (Nat.floor_lt (by linarith)).1 hm1
    have hm2' : (m : ℝ) ≤ lam * (1 + δ) := (Nat.le_floor_iff' (by
      omega)).1 hm2
    have hmun : mu ≤ n := Nat.ceil_le.1 hn1
    have hm2 : 2 ≤ m := by
      have : (1 : ℝ) < m := by linarith
      exact_mod_cast this
    have hm2n' : 2 ≤ m * n := le_trans hm2 <| Nat.le_mul_of_pos_right m <| by
      have : (1 : ℝ) ≤ n := by linarith
      exact_mod_cast this
    refine ⟨by omega, ?_⟩
    rw [Nat.cast_sub <| by omega]
    push_cast
    have hmn : (m : ℝ) * n ≤ lam * (1 + δ) * (2 * mu) :=
      mul_le_mul hm2' ((Nat.le_floor_iff (by linarith)).1 hn2) (by linarith) <| by nlinarith
    have h4 : lam * (1 + δ) * (2 * mu) ≤ 4 * (lam * mu) := by
      rw [show lam * (1 + δ) * (2 * mu) = 2 * (1 + δ) * (lam * mu) by ring]
      exact mul_le_mul_of_nonneg_right (by linarith) <| by nlinarith
    linarith
  -- each monomial is bounded by the box estimate
  have hmono : ∀ S ∈ 𝒮, |∑ m ∈ Ioc ⌊lam⌋₊ ⌊lam * (1 + δ)⌋₊, ∑ n ∈ Icc ⌈mu⌉₊ ⌊2 * mu⌋₊,
      primeProxyDiff x γ j m * βb n * clampOne (monoRest q cw K x u v B S (m * n - 1) / 𝒩) *
        markedWeight Finset.univ q (fun i => band x <| distExponent K x S i) (m * n - 1)| ≤
      C₂ * (lam * mu) * Real.log x ^ᵣ (-12) := by
    intro S hS
    have hwin : ∀ i, 11 / 100 ≤ distExponent K x S i ∧ distExponent K x S i ≤ 19 / 100 :=
      fun i => inertExponent_mem hE.one_le_K hE.logLog_pos hE.layout i.isLt <| (fun c =>
        mem_range.1 <| ((mem_clusterSets.1 hS) c).2 <| distIndex_mem ((mem_clusterSets.1 hS) c).1) i
    have hgap : ∀ i i' : Fin K, i < i' →
        distExponent K x S i + 4 / 100 / K ≤ distExponent K x S i' := fun i i' h =>
      distExponent_gap hE.one_le_K hE.logLog_pos hE.layout hS h
    have hdisj := layout_disjoint (N' := N') hE.one_le_K hE.log_gt hE.logLog_pos hE.layout
    have hF : ∀ h, ‖((clampOne <| monoRest q cw K x u v B S h / 𝒩 : ℝ) : ℂ)‖ ≤ 1 := fun h => by
      rw [Complex.norm_real, Real.norm_eq_abs]; exact abs_clampOne_le _
    have hFinv : ∀ i h, ∀ p ∈ band x <| distExponent K x S i,
        ((clampOne <| monoRest q cw K x u v B S (p * h) / 𝒩 : ℝ) : ℂ) =
          ((clampOne <| monoRest q cw K x u v B S h / 𝒩 : ℝ) : ℂ) := by
      intro i h p hp
      rw [monoRest_prime_mul u v B hS hdisj i hp (hE.small _ (hwin i).2 p hp) h]
    have hβ : ∀ n, (βb n : ℂ) ≠ 0 → mu < n ∧ (n : ℝ) ≤ 2 * mu ∧
        (∀ p ∈ n.primeFactors, Real.exp (Real.log x ^ᵣ (28 / 100)) ≤ p) ∧
        ‖(βb n : ℂ)‖ ≤ Real.log x ^ᵣ 3 := by
      intro n hn
      have hnI : n ∈ Ioc ⌊mu⌋₊ ⌊mu * (1 + δ)⌋₊ := by
        by_contra h
        exact hn <| by simp only [hβb, h, ↓reduceIte, Complex.ofReal_zero]
      rw [show βb n = βc n by simp only [hβb, hnI, ↓reduceIte]] at hn ⊢
      obtain ⟨hpf, h0, h3⟩ := hβc n fun h => hn <| by rw [h, Complex.ofReal_zero]
      obtain ⟨hn1, hn2⟩ := mem_Ioc.1 hnI
      have hn2' : (n : ℝ) ≤ mu * (1 + δ) := (Nat.le_floor_iff' (by omega)).1 hn2
      refine ⟨(Nat.floor_lt (by linarith)).1 hn1, by nlinarith, hpf, ?_⟩
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h0]
      exact h3
    have hb := hbox (distExponent K x S) (fun h => (clampOne <| monoRest q cw K x u v B S h / 𝒩 : ℂ))
      lam mu lam (lam * (1 + δ)) j (fun n => (βb n : ℂ)) hwin hgap hF hFinv hlam hmu h1 h2
      le_rfl (by nlinarith) hj1 hj2 hβ
    calc _ = ‖((∑ m ∈ Ioc ⌊lam⌋₊ ⌊lam * (1 + δ)⌋₊, ∑ n ∈ Icc ⌈mu⌉₊ ⌊2 * mu⌋₊,
            primeProxyDiff x γ j m * βb n *
              clampOne (monoRest q cw K x u v B S (m * n - 1) / 𝒩) *
              markedWeight Finset.univ q (fun i => band x <| distExponent K x S i) (m * n - 1) :
                ℝ) : ℂ)‖ := by rw [Complex.norm_real, Real.norm_eq_abs]
      _ ≤ _ := by
          push_cast
          exact hb
  -- expand the endpoint and sum over the monomials
  have hexp : ∑ m ∈ Ioc ⌊lam⌋₊ ⌊lam * (1 + δ)⌋₊, ∑ n ∈ Ioc ⌊mu⌋₊ ⌊mu * (1 + δ)⌋₊,
        endpoint q cw K CN x u v B (m * n - 1) * primeProxyDiff x γ j m * βc n =
      ∑ S ∈ 𝒮, 𝒩 * ∑ m ∈ Ioc ⌊lam⌋₊ ⌊lam * (1 + δ)⌋₊, ∑ n ∈ Icc ⌈mu⌉₊ ⌊2 * mu⌋₊,
        primeProxyDiff x γ j m * βb n * clampOne (monoRest q cw K x u v B S (m * n - 1) / 𝒩) *
          markedWeight Finset.univ q (fun i => band x <| distExponent K x S i) (m * n - 1) := by
    have hrow : ∀ m ∈ Ioc ⌊lam⌋₊ ⌊lam * (1 + δ)⌋₊,
        ∑ n ∈ Ioc ⌊mu⌋₊ ⌊mu * (1 + δ)⌋₊,
          endpoint q cw K CN x u v B (m * n - 1) * primeProxyDiff x γ j m * βc n =
        ∑ n ∈ Icc ⌈mu⌉₊ ⌊2 * mu⌋₊,
          endpoint q cw K CN x u v B (m * n - 1) * primeProxyDiff x γ j m * βb n := by
      intro m _
      rw [← sum_Icc_ite_Ioc_real (by linarith) hδ1]
      refine sum_congr rfl fun n _ => ?_
      simp only [hβb]
      split_ifs <;> simp
    rw [sum_congr rfl hrow]
    have hpt : ∀ m ∈ Ioc ⌊lam⌋₊ ⌊lam * (1 + δ)⌋₊, ∀ n ∈ Icc ⌈mu⌉₊ ⌊2 * mu⌋₊,
        endpoint q cw K CN x u v B (m * n - 1) * primeProxyDiff x γ j m * βb n =
          ∑ S ∈ 𝒮, 𝒩 * (primeProxyDiff x γ j m * βb n *
            clampOne (monoRest q cw K x u v B S (m * n - 1) / 𝒩) *
            markedWeight Finset.univ q (fun i => band x <| distExponent K x S i) (m * n - 1)) := by
      intro m hm n hn
      obtain ⟨hh1, hh2⟩ := hn_range m hm n hn
      rw [endpoint_eq_sum q cw hE.q_pos.ne' K CN x u v B, sum_mul, sum_mul]
      refine sum_congr rfl fun S hS => ?_
      have hcl : 𝒩 * clampOne (monoRest q cw K x u v B S (m * n - 1) / 𝒩) =
          monoRest q cw K x u v B S (m * n - 1) := by
        rw [clampOne_of_abs_le <| by rw [abs_div, abs_of_pos hE.norm_pos]; exact
          (div_le_one hE.norm_pos).2 <| hE.rest_le S hS _ hh1 hh2]
        field_simp [hE.norm_pos.ne']
      generalize clampOne (monoRest q cw K x u v B S (m * n - 1) / 𝒩) = C at hcl ⊢
      rw [← hcl]
      unfold distExponent
      ring
    rw [sum_congr rfl fun m hm => sum_congr rfl fun n hn => hpt m hm n hn]
    simp only [mul_sum]
    rw [sum_congr rfl fun m _ => sum_comm, sum_comm]
  rw [hexp]
  calc _ ≤ ∑ _S ∈ 𝒮, 𝒩 * (C₂ * (lam * mu) * Real.log x ^ᵣ (-12)) :=
      le_trans (abs_sum_le_sum_abs _ _) <| by
        refine sum_le_sum fun S hS => ?_
        rw [abs_mul, abs_of_pos hE.norm_pos]
        exact mul_le_mul_of_nonneg_left (hmono S hS) hE.norm_pos.le
    _ = _ := by rw [sum_const, nsmul_eq_mul]; ring

end

/-!
# Freezing the cutoff on a box

On a box `m ∈ (λ, λ(1+δ)]`, `n ∈ (μ, μ(1+δ)]` replace `Φ((mn - 1)/x)` by the constant
`Φ(λμ/x)`. The difference is at most `D₁ (3δ(κx + 1) + 1)/x` by the mean value theorem, and
vanishes unless `λμ ≤ κx + 1`, in which case `mn ≤ 4(κx + 1)`.
-/

variable {κ CΦ x : ℝ} {M : ℕ → ℝ} {Φ : ℝ → ℝ} (hΦ : IsCutoff κ CΦ M x Φ)
include hΦ

/-- A cutoff in the class is Lipschitz with constant `M₁ T^{C_Φ}`. -/
theorem abs_sub_le_of_isCutoff (a b : ℝ) :
    |Φ a - Φ b| ≤ M 1 * logLog x ^ (CΦ * 1) * |a - b| := by
  obtain ⟨hsmooth, -, -, hder⟩ := hΦ
  have h := Convex.norm_image_sub_le_of_norm_deriv_le (s := Set.univ) (f := Φ)
    (fun y _ => (hsmooth.differentiable <| by simp) y) (fun y _ => by
      have := hder 1 y
      rwa [iteratedDeriv_one, ← Real.norm_eq_abs] at this) convex_univ
    (Set.mem_univ b) <| Set.mem_univ a
  simpa using h

/-- The derivative bound of a cutoff is nonnegative. -/
theorem cutoff_deriv_bound_nonneg (r : ℕ) : 0 ≤ M r * logLog x ^ (CΦ * r) :=
  abs_nonneg _ |>.trans <| hΦ.2.2.2 r 0

/-- The frozen cutoff on a box. -/
theorem abs_cutoff_freeze_le
    (hx : 0 < x) (hκ : 1 < κ) {lam mu δ : ℝ} (hlam : 0 ≤ lam) (hmu : 0 ≤ mu) (hδ0 : 0 ≤ δ)
    (hδ1 : δ ≤ 1) {m n : ℕ} (hm1 : lam < m) (hm2 : (m : ℝ) ≤ lam * (1 + δ)) (hn1 : mu < n)
    (hn2 : (n : ℝ) ≤ mu * (1 + δ)) :
    |Φ ((((m * n : ℕ) : ℝ) - 1) / x) - Φ (lam * mu / x)| ≤
      (if (m * n : ℝ) ≤ 4 * (κ * x + 1) then
        M 1 * logLog x ^ (CΦ * 1) * ((3 * δ * (κ * x + 1) + 1) / x) else 0) := by
  have hsupp := hΦ.2.2.1
  have hmn1 := mul_lt_mul'' hm1 hn1 hlam hmu
  have hmn2 : (m : ℝ) * n ≤ lam * mu * (1 + δ) ^ 2 := le_of_le_of_eq (mul_le_mul hm2 hn2 (by positivity) <| by positivity) <| by ring
  by_cases hz : Φ ((((m * n : ℕ) : ℝ) - 1) / x) = 0 ∧ Φ (lam * mu / x) = 0
  · rw [hz.1, hz.2, sub_zero, abs_zero]
    have h1 := cutoff_deriv_bound_nonneg hΦ 1
    push_cast at h1
    split_ifs
    · positivity
    · exact le_rfl
  · -- `λμ ≤ κx + 1`
    have hlm : lam * mu ≤ κ * x + 1 := by
      rcases not_and_or.1 hz with h | h
      · have := hsupp _ h |>.2
        rw [div_le_iff₀ hx] at this
        push_cast at this
        linarith
      · have := hsupp _ h |>.2
        rw [div_le_iff₀ hx] at this
        linarith
    have hX : (m : ℝ) * n ≤ 4 * (κ * x + 1) := by
      have : (1 + δ) ^ 2 ≤ 4 := by nlinarith
      calc _ ≤ (κ * x + 1) * 4 := le_trans hmn2 <| mul_le_mul hlm this (by positivity) <| by positivity
        _ = _ := by ring
    simp only [hX, ↓reduceIte]
    refine abs_sub_le_of_isCutoff hΦ _ _ |>.trans ?_
    have h1 := cutoff_deriv_bound_nonneg hΦ 1
    push_cast at h1
    refine mul_le_mul_of_nonneg_left ?_ h1
    rw [← sub_div, abs_div, abs_of_pos hx]
    refine div_le_div_of_nonneg_right ?_ hx.le
    push_cast
    rw [abs_le]
    have h3 : (m : ℝ) * n - lam * mu ≤ 3 * δ * (lam * mu) := by
      have : lam * mu * (1 + δ) ^ 2 - lam * mu ≤ 3 * δ * (lam * mu) := by
        have : 0 ≤ lam * mu := by positivity
        nlinarith
      linarith
    have h4 : 3 * δ * (lam * mu) ≤ 3 * δ * (κ * x + 1) :=
      mul_le_mul_of_nonneg_left hlm <| by positivity
    constructor <;> linarith

end Erdos408.TypeII
