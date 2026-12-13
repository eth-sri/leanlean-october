module

public import Erdos408.OneSided.Goodness

/-!
# Growth facts for the decomposition

With `L = log x`, eventually in `x`:

* `x^γ ≥ 2` for `γ ≥ L^{-1/100}`;
* `5 e^{2K L^{1/5}} ≤ W = exp(L^{0.24})`, so `5Y < W` whenever a label product exceeds `Y`;
* `(17X)^{3/4} e^{2K L^{1/5}} ≤ X` for `X ≥ x/C_X`, so `Y ≤ X^{1/4}` in PD (3.9);
* `e^{2KJ L^{1/5}} < 2^{⌊L⌋ + 1}`, so every pad product lies in a dyad `k ≤ ⌊L⌋`;
* `c L^E e^{-L^{a₋}} ≤ L^{-D'}`.
-/

@[expose] public section

namespace Erdos408.OneSided

section
open Filter

/-- Eventually `L^c ≥ M`, for `c > 0`. -/
theorem eventually_le_rpow_log {c : ℝ} (hc : 0 < c) (M : ℝ) :
    ∀ᶠ x : ℝ in atTop, M ≤ Real.log x ^ c :=
  tendsto_rpow_atTop hc |>.comp Real.tendsto_log_atTop |>.eventually_ge_atTop M

/-- Eventually `x^γ ≥ 2` for every `γ ≥ L^{-1/100}`. -/
theorem eventually_two_le_rpow :
    ∀ᶠ x : ℝ in atTop, ∀ γ : ℝ, Real.log x ^ (-(1 / 100 : ℝ)) ≤ γ → 2 ≤ x ^ γ := by
  filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop 1, eventually_ge_atTop 1]
    with x hL hx γ hγ
  -- `L · L^{-1/100} ≥ L · L⁻¹ = 1`
  have h₁ : (Real.log x)⁻¹ ≤ Real.log x ^ (-(1 / 100 : ℝ)) := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hL <| by norm_num
  have h₂ : 1 ≤ Real.log x * Real.log x ^ (-(1 / 100 : ℝ)) := by
    calc _ = Real.log x * (Real.log x)⁻¹ := mul_inv_cancel₀ (by linarith) |>.symm
      _ ≤ _ := by gcongr
  exact le_trans (le_trans (by linarith) <| Real.add_one_le_exp _) <| le_of_eq_of_le (Real.rpow_def_of_pos (by linarith) _).symm <| Real.rpow_le_rpow_of_exponent_le hx hγ

/-- Eventually `5 e^{2K L^{1/5}} ≤ W`. -/
theorem eventually_five_mul_exp_le_roughLevel (K : ℕ) :
    ∀ᶠ x : ℝ in atTop,
      5 * Real.exp (2 * K * Real.log x ^ᵣ (1 / 5)) ≤ roughLevel x := by
  filter_upwards [eventually_le_rpow_log (by norm_num : (0 : ℝ) < 1 / 25) (2 * K + 2),
    Real.tendsto_log_atTop.eventually_ge_atTop 1] with x hx hL
  have h5 := Real.one_le_rpow hL (by norm_num : (0 : ℝ) ≤ 1 / 5)
  -- `L^{0.24} = L^{1/5} L^{1/25} ≥ (2K + 2) L^{1/5}`
  have hsplit : Real.log x ^ᵣ 0.24 =
      Real.log x ^ᵣ (1 / 5) * Real.log x ^ᵣ (1 / 25) := by
    rw [← Real.rpow_add <| by linarith]
    norm_num
  have hlog5 : Real.log 5 < 2 := by
    rw [Real.log_lt_iff_lt_exp <| by norm_num]
    have := Real.exp_one_gt_d9
    have : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    nlinarith
  have h5e : 5 * Real.exp (2 * K * Real.log x ^ᵣ (1 / 5)) =
      Real.exp (Real.log 5 + 2 * K * Real.log x ^ᵣ (1 / 5)) := by
    rw [Real.exp_add, Real.exp_log <| by norm_num]
  unfold roughLevel
  rw [h5e, hsplit]
  refine Real.exp_le_exp.2 ?_
  nlinarith

/-- Eventually `(17X)^{3/4} e^{2K L^{1/5}} ≤ X` for every `X ≥ x/C_X`. -/
theorem eventually_rpow_mul_exp_le {CX : ℝ} (hCX : 1 ≤ CX) (K : ℕ) :
    ∀ᶠ x : ℝ in atTop, ∀ X : ℝ, x / CX ≤ X →
      (17 * X) ^ᵣ (3 / 4) * Real.exp (2 * K * Real.log x ^ᵣ (1 / 5)) ≤ X := by
  filter_upwards [eventually_le_rpow_log (by norm_num : (0 : ℝ) < 4 / 5) (16 * K + 1),
    Real.tendsto_log_atTop.eventually_ge_atTop (2 * (4 * Real.log 17 + Real.log CX) + 1),
    eventually_gt_atTop CX] with x hx hL hxC X hX
  have hL1 : 1 ≤ Real.log x := by
    have := Real.log_nonneg hCX
    have := Real.log_nonneg <| show (1 : ℝ) ≤ 17 by norm_num
    linarith
  have hC0 : 0 < CX := by linarith
  have hxC0 : 0 < x / CX := div_pos (by linarith) hC0
  have hX0 := hxC0.trans_le hX
  have h5 := Real.one_le_rpow hL1 (by norm_num : (0 : ℝ) ≤ 1 / 5)
  -- `L ≥ 16K L^{1/5}`, from `L = L^{1/5} L^{4/5}`
  have hLsplit : Real.log x = Real.log x ^ᵣ (1 / 5) * Real.log x ^ᵣ (4 / 5) := by
    rw [← Real.rpow_add <| by linarith]
    norm_num
  have hKL : 16 * K * Real.log x ^ᵣ (1 / 5) ≤ Real.log x := by
    have h := mul_le_mul_of_nonneg_left hx <| zero_le_one.trans h5
    exact le_of_le_of_eq (by nlinarith)
      hLsplit.symm
  -- `17 e^{2K L^{1/5}} ≤ (x/C_X)^{1/4} ≤ X^{1/4}`
  have hquarter : 17 * Real.exp (2 * K * Real.log x ^ᵣ (1 / 5)) ≤ X ^ᵣ (1 / 4) := by
    calc 17 * Real.exp (2 * K * Real.log x ^ᵣ (1 / 5))
        = Real.exp (Real.log 17 + 2 * K * Real.log x ^ᵣ (1 / 5)) := by
          rw [Real.exp_add, Real.exp_log <| by norm_num]
      _ ≤ (x / CX) ^ᵣ (1 / 4) :=
        le_of_le_of_eq (by
          refine Real.exp_le_exp.2 ?_
          rw [Real.log_div (by linarith) hC0.ne']
          nlinarith) (Real.rpow_def_of_pos hxC0 _).symm
      _ ≤ _ := Real.rpow_le_rpow hxC0.le hX <| by norm_num
  have h17 : (17 : ℝ) ^ᵣ (3 / 4) ≤ 17 := le_of_le_of_eq (Real.rpow_le_rpow_of_exponent_le (by norm_num) <| by norm_num)
      <| Real.rpow_one 17
  have hXsplit : X = X ^ᵣ (3 / 4) * X ^ᵣ (1 / 4) := by
    rw [← Real.rpow_add hX0]
    norm_num
  rw [Real.mul_rpow (by norm_num) hX0.le]
  calc _ ≤ 17 * (X ^ᵣ (3 / 4) * Real.exp (2 * K * Real.log x ^ᵣ (1 / 5))) :=
      le_of_eq_of_le (by
        ring) <| mul_le_mul_of_nonneg_right h17 <| by positivity
    _ = X ^ᵣ (3 / 4) * (17 * Real.exp (2 * K * Real.log x ^ᵣ (1 / 5))) := by ring
    _ ≤ X := le_of_le_of_eq (by
        gcongr) hXsplit.symm

/-- Eventually `e^{2KJ L^{1/5}} < 2^{⌊L⌋ + 1}` with `J = ⌊L^{1/100}⌋`. -/
theorem eventually_exp_lt_two_pow (K : ℕ) :
    ∀ᶠ x : ℝ in atTop,
      Real.exp (2 * K * padCount x * Real.log x ^ᵣ (1 / 5)) <
        2 ^ (⌊Real.log x⌋₊ + 1) := by
  filter_upwards [eventually_le_rpow_log (by norm_num : (0 : ℝ) < 79 / 100) (4 * K + 1),
    Real.tendsto_log_atTop.eventually_ge_atTop 1] with x hx hL
  set L := Real.log x
  have hJ : (padCount x : ℝ) ≤ L ^ᵣ (1 / 100) := Nat.floor_le <| by positivity
  -- `2KJ L^{1/5} ≤ 2K L^{21/100} ≤ L/2 < L log 2 < (⌊L⌋ + 1) log 2`
  have hsplit : L = L ^ᵣ (21 / 100) * L ^ᵣ (79 / 100) := by
    rw [← Real.rpow_add <| by linarith]
    norm_num
  have h21 : L ^ᵣ (1 / 100) * L ^ᵣ (1 / 5) = L ^ᵣ (21 / 100) := by
    rw [← Real.rpow_add <| by linarith]
    norm_num
  have h21' := Real.one_le_rpow hL (by norm_num : (0 : ℝ) ≤ 21 / 100)
  have h15 : 0 ≤ L ^ᵣ (1 / 5) := by positivity
  have hle : 2 * K * padCount x * L ^ᵣ (1 / 5) ≤ L / 2 := by
    calc 2 * K * padCount x * L ^ᵣ (1 / 5) ≤ 2 * K * L ^ᵣ (1 / 100) * L ^ᵣ (1 / 5) := by
          gcongr
      _ = 2 * K * L ^ᵣ (21 / 100) := by rw [mul_assoc, h21]
      _ ≤ L ^ᵣ (21 / 100) * L ^ᵣ (79 / 100) / 2 := by
          have h := mul_le_mul_of_nonneg_left hx <| zero_le_one.trans h21'
          nlinarith
      _ = L / 2 := by rw [← hsplit]
  have hlog2 : 1 / 2 < Real.log 2 := by
    have := Real.log_two_gt_d9
    linarith
  have hfl : L < (⌊L⌋₊ + 1 : ℕ) := by
    push_cast
    exact Nat.lt_floor_add_one L
  calc _
      < Real.exp ((⌊L⌋₊ + 1 : ℕ) * Real.log 2) := by
        refine Real.exp_lt_exp.2 ?_
        nlinarith
    _ = _ := by
        rw [Real.exp_nat_mul, Real.exp_log <| by norm_num]

/-- Eventually `c L^E e^{-L^{a}} ≤ L^{-D'}`, for `a > 0`. -/
theorem eventually_mul_rpow_mul_exp_le {a : ℝ} (ha : 0 < a) (c E D' : ℝ) :
    ∀ᶠ x : ℝ in atTop,
      c * Real.log x ^ E * Real.exp (-Real.log x ^ a) ≤ Real.log x ^ (-D') := by
  set s := (E + D' + 1) / a
  have hexp := tendsto_exp_div_rpow_atTop s |>.comp
    <| tendsto_rpow_atTop ha |>.comp Real.tendsto_log_atTop
  filter_upwards [hexp.eventually_gt_atTop 1, Real.tendsto_log_atTop.eventually_ge_atTop 1,
    Real.tendsto_log_atTop.eventually_ge_atTop c] with x hx hL hLc
  set L := Real.log x
  have hx' : 1 < Real.exp (L ^ a) / (L ^ a) ^ s := hx
  -- `e^{L^a} > (L^a)^s = L^{E + D' + 1}`
  rw [← Real.rpow_mul <| by linarith, mul_div_cancel₀ _ ha.ne', one_lt_div <| by positivity] at hx'
  have hL0 : 0 < L := by linarith
  have key : c * L ^ E ≤ L ^ (-D') * Real.exp (L ^ a) := by
    calc c * L ^ E ≤ L * L ^ E := mul_le_mul_of_nonneg_right hLc <| by positivity
      _ = L ^ (-D') * L ^ (E + D' + 1) := by
          rw [← Real.rpow_add hL0, show -D' + (E + D' + 1) = E + 1 by ring,
            Real.rpow_add hL0, Real.rpow_one]
          ring
      _ ≤ L ^ (-D') * Real.exp (L ^ a) := by
          gcongr
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ <| Real.exp_pos _]
  exact key

end

/-!
# Pads, lists and states

The bookkeeping for the change of variables of PD Lemma 4.1
(`blueprint/one_sided_type_ii.md` §4).

* Pads are a tuple `z` indexed by `Fin K × Fin J`, with `z (i, h)` in band `i`. Appending
  a label tuple `p` as the last slot gives the lists `padList z p`, with list product
  `D ∏ p_i`, where `D = ∏ z` is the pad product.
* The labels of a list divide `P₁` exactly when their product does, and for
  `P₁ = (list product) m` with `m` rough the band count is `KM`, so the damping is one.
* A position `(N m, s)` whose band part `N` divides no rough integer is primitive as soon
  as every common prime of `m` and `s` divides a nonzero `t` with `|t| < W`.
* `rowEntry` is the entry of `𝒯` as a function of the underlying positions and lists.
-/

/-! ### Pads and lists -/

open Finset
variable {K : ℕ}

/-- The pad tuples: a prime of band `i` at each slot `(i, h)`. -/
noncomputable def padSet (x : ℝ) (d : Data K) (J : ℕ) : Finset (Fin K × Fin J → ℕ) :=
  Fintype.piFinset fun c => band x <| d.a c.1

section
variable {J : ℕ}

section
variable (z : Fin K × Fin J → ℕ) (p : Fin K → ℕ)

/-- The lists with pads `z` and last slots `p`. -/
def padList : Lists K J :=
  fun i => Fin.snoc (fun h => z (i, h)) <| p i

@[simp]
theorem padList_castSucc (i : Fin K)
    (h : Fin J) : padList z p i h.castSucc = z (i, h) :=
  Fin.snoc_castSucc (α := fun _ => ℕ) _ _ _

@[simp]
theorem padList_last (i : Fin K) :
    padList z p i (Fin.last J) = p i :=
  Fin.snoc_last (α := fun _ => ℕ) _ _

end

/-- `padList z p = l` exactly when `z` and `p` are the slots of `l`. -/
theorem padList_eq_iff {z : Fin K × Fin J → ℕ} {p : Fin K → ℕ} {l : Lists K J} :
    padList z p = l ↔ (∀ c, z c = l c.1 c.2.castSucc) ∧ ∀ i, p i = l i (Fin.last J) := by
  constructor
  · rintro rfl
    simp
  · rintro ⟨hz, hp⟩
    funext i h
    induction h using Fin.lastCases with
    | last => rw [padList_last, hp]
    | cast h => rw [padList_castSucc, hz]

section
variable (z : Fin K × Fin J → ℕ) (p : Fin K → ℕ)

/-- The pad product of `padList z p` is `∏ z`. -/
theorem padProd_padList :
    padProd (padList z p) = ∏ c, z c := by
  simp [padProd, Fintype.prod_prod_type]

/-- The last product of `padList z p` is `∏ p`. -/
theorem lastProd_padList :
    lastProd (padList z p) = ∏ i, p i := by
  simp [lastProd]

/-- The list product of `padList z p` is `(∏ z) ∏ p`. -/
theorem listProd_padList :
    listProd (padList z p) = (∏ c, z c) * ∏ i, p i := by
  simp [listProd, Fin.prod_univ_castSucc, prod_mul_distrib, Fintype.prod_prod_type]

end

/-- A list product is positive when every label is prime. -/
theorem listProd_pos {l : Lists K J} (hl : ∀ i h, l i h |>.Prime) : 0 < listProd l :=
  prod_pos fun i _ => prod_pos fun h _ => hl i h |>.pos

end

section
variable {x : ℝ} {d : Data K} {J : ℕ} {l : Lists K J} (hl : l ∈ lists x d J) (i : Fin K)
include hl

/-- The labels of a list in `lists` are primes of their bands. -/
theorem lists_slot_mem_band (h : Fin <| J + 1) : l i h ∈ band x (d.a i) := by
  unfold lists at hl
  grind

/-- The lists in `lists` are injective in each group. -/
theorem lists_group_injective : Function.Injective <| l i := by
  exact mem_filter.1 hl |>.2 i

end

/-- A prime dividing a list product is one of the labels. -/
theorem exists_eq_of_prime_dvd_listProd {J : ℕ} {l : Lists K J} (hl : ∀ i h, l i h |>.Prime)
    {r : ℕ} (hr : r.Prime) (hdvd : r ∣ listProd l) : ∃ i h, r = l i h := by
  obtain ⟨i, -, hi⟩ := Prime.dvd_finsetProd_iff hr.prime _ |>.1 hdvd
  obtain ⟨h, -, hh⟩ := Prime.dvd_finsetProd_iff hr.prime _ |>.1 hi
  exact ⟨i, h, Nat.prime_dvd_prime_iff_eq hr (hl i h) |>.1 hh⟩

section
variable {x : ℝ} {d : Data K} (hdisj : ∀ i j, i ≠ j → Disjoint (band x <| d.a i) (band x <| d.a j))
  (hrough : ∀ i, ∀ r ∈ band x <| d.a i, ∀ m : ℕ, m ≠ 0 → IsRough x m → ¬ r ∣ m) {J : ℕ}
  {l : Lists K J} (hl : l ∈ lists x d J)
include hdisj hl

/-- With disjoint bands, the labels of a list in `lists` are distinct primes, so they all
divide `N` exactly when their product does. -/
theorem listProd_dvd_of_mem_lists {N : ℕ} (hN : ∀ i h, l i h ∣ N) :
    listProd l ∣ N := by
  have hprime := fun i h =>
    mem_filter.1 (lists_slot_mem_band hl i h) |>.2
  -- the labels are injective on `Fin K × Fin (J + 1)`
  have hinj : Function.Injective fun c : Fin K × Fin (J + 1) => l c.1 c.2 := by
    rintro ⟨i, h⟩ ⟨i', h'⟩ heq
    simp only at heq
    have hii : i = i' := by
      by_contra hne
      exact disjoint_left.1 (hdisj i i' hne) (lists_slot_mem_band hl i h)
        <| heq ▸ lists_slot_mem_band hl i' h'
    subst hii
    rw [lists_group_injective hl i heq]
  rw [show listProd l = ∏ r ∈ univ.image fun c : Fin K × Fin (J + 1) => l c.1 c.2, r by
    rw [prod_image fun c _ c' _ h => hinj h, listProd, ← Fintype.prod_prod_type']]
  refine Finset.prod_primes_dvd N (fun r hr => ?_) fun r hr => ?_
  · obtain ⟨c, -, rfl⟩ := mem_image.1 hr
    exact hprime c.1 c.2 |>.prime
  grind

include hrough in
/-- With disjoint bands whose primes divide no rough integer, the band count of
`(list product) m` with `m` rough is `K (J + 1)`: in band `i` the primes dividing it are the
labels of group `i`. -/
theorem bandCount_listProd_mul {m : ℕ} (hm : m ≠ 0) (hmr : IsRough x m) :
    bandCount x d (listProd l * m) = K * (J + 1) := by
  have hband : ∀ i, primeCount (band x <| d.a i) (listProd l * m) = J + 1 := by
    intro i
    unfold primeCount
    have hset : (band x <| d.a i).filter (· ∣ listProd l * m) = univ.image (l i) := by
      ext r
      simp only [mem_filter, mem_image, mem_univ, true_and]
      constructor
      · rintro ⟨hr, hdvd⟩
        have hrp := mem_filter.1 hr |>.2
        rcases Nat.Prime.dvd_mul hrp |>.1 hdvd with hdl | hdm
        · obtain ⟨i', h, rfl⟩ := exists_eq_of_prime_dvd_listProd (fun i h =>
          mem_filter.1 (lists_slot_mem_band hl i h) |>.2) hrp hdl
          by_cases hii : i = i'
          · grind
          · exact absurd (lists_slot_mem_band hl i' h) <| disjoint_left.1 (hdisj i i' hii) hr
        · exact absurd hdm <| hrough i r hr m hm hmr
      · rintro ⟨h, rfl⟩
        refine ⟨lists_slot_mem_band hl i h, Dvd.dvd.mul_right ?_ _⟩
        exact dvd_prod_of_mem _ (mem_univ h) |>.trans <| dvd_prod_of_mem _ <| mem_univ i
    rw [hset, card_image_of_injective _ <| lists_group_injective hl i, card_univ,
      Fintype.card_fin]
  simp only [bandCount, hband, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]

end

/-! ### Automatic primitivity -/

/-- `(N m, s)` is primitive when the band part `N` has no prime factor dividing `s`, `s` is
rough, and every common prime of `m` and `s` divides a nonzero `t` with `|t| < W`
(PD §3.2, after (3.18)). -/
theorem coprime_mul_of_isRough {x : ℝ} {N m s : ℕ} (hN : ∀ r, r.Prime → r ∣ N → ¬ r ∣ s)
    (hs : s ≠ 0) (hsr : IsRough x s) {t : ℤ} (ht : t ≠ 0) (htW : |(t : ℝ)| < roughLevel x)
    (hms : ∀ r : ℕ, r.Prime → r ∣ m → r ∣ s → (r : ℤ) ∣ t) : Nat.Coprime (N * m) s := by
  by_contra hcop
  obtain ⟨r, hr, hrNm, hrs⟩ := Nat.Prime.not_coprime_iff_dvd.1 hcop
  rcases Nat.Prime.dvd_mul hr |>.1 hrNm with hrN | hrm
  · exact hN r hr hrN hrs
  -- a common prime of `m` and `s` exceeds `W > |t|` and divides `t`
  have hW := hsr r <| Nat.mem_primeFactors.2 ⟨hr, hrs, hs⟩
  have hle' : (r : ℝ) ≤ |(t : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast (Int.le_of_dvd (abs_pos.2 ht) <| dvd_abs _ _ |>.2 <| hms r hr hrm hrs)
  linarith

/-! ### Entries of the row operation -/

open scoped Classical in
/-- The entry of `𝒯` from `(P, p)` to `(Q, p')`, as a function of the underlying positions
and lists. -/
noncomputable def rowEntry (q A₀ x : ℝ) (d : Data K) (Y d₀ : ℝ)
    (u u' : (ℕ × ℕ) × Lists K (padCount x)) : ℂ :=
  if (∀ i (h : Fin <| padCount x), u'.2 i h.castSucc = u.2 i h.castSucc) ∧
      (∀ i i' h', u'.2 i (Fin.last _) ≠ u.2 i' h') ∧
      d₀ ≤ (padProd u.2 : ℝ) ∧ (padProd u.2 : ℝ) < 2 * d₀ ∧
      (padProd u.2 : ℤ) ∣ det u.1 u'.1 then
    (((d.bandMass x)⁻¹ * (d₀ / padProd u.2) * dyadicBump (lastProd u.2 / Y) *
        dyadicBump (lastProd u'.2 / Y) * plateau ((det u.1 u'.1 / padProd u.2 : ℤ) / Y) *
        q ^ (((bandCount x d u.1.1 : ℝ) - K * (padCount x + 1)) / 2 +
          ((bandCount x d u'.1.1 : ℝ) - K * (padCount x + 1)) / 2) : ℝ) : ℂ) *
      ((if det u.1 u'.1 / padProd u.2 = (lastProd u.2 : ℤ) - lastProd u'.2 then 1
          else 0) -
        arcIntegral A₀ x Y
          (det u.1 u'.1 / padProd u.2 - lastProd u.2 + lastProd u'.2))
  else 0

/-- `⟨f, 𝒯 f⟩` as a double sum over the underlying states. -/
theorem rowPairing_eq (q A₀ x : ℝ) (d : Data K) (Y d₀ : ℝ) :
    rowPairing q A₀ x d Y d₀ = (stateMass x d : ℂ) *
      ∑ u ∈ states x d Y d₀, ∑ u' ∈ states x d Y d₀,
        star (star (d.α <| u.1.1 / listProd u.2) * d.β u.1.2) *
          (rowEntry q A₀ x d Y d₀ u u' * (star (d.α <| u'.1.1 / listProd u'.2) * d.β u'.1.2)) := by
  unfold rowPairing stateInner
  congr 1
  simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
  rw [← sum_coe_sort <| states x d Y d₀]
  refine sum_congr rfl fun s _ => ?_
  rw [← sum_coe_sort <| states x d Y d₀]
  rfl

end Erdos408.OneSided
