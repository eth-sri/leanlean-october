module

public import Mathlib.Data.Fin.Tuple.Finset
public import Erdos408.Extraction.TypeII.Box
public import Erdos408.Extraction.TypeII.ProxySums

/-!
# Sums over tuples

Sums over `r`-tuples `m ∈ S^r` of positive integers weighted by `∏ v_k(m_k)`.

* Splitting off coordinate `i`: `∑_{m ∈ S^{r+1}} G(m) = ∑_{m₀ ∈ S} ∑_{m' ∈ S^r} G(m₀ ⋆ m')`.
* Telescoping: `∏ A(m_k) - ∏ B(m_k)` is a sum over `i` of hybrid products with
  `A - B` at `i`, `B` before `i` and `A` after.
* Mass bounds: the tuples with `∏ m ≤ X` have mass `≤ X ∏_k ∑ v_k(a)/a`, and
  `≤ c X ∏_{k ≥ 1} ∑ v_k(a)/a` if `∑_{a ≤ w} v_0(a) ≤ c w`.
* The number of ordered factorizations `n = m_1 ⋯ m_r` is at most `r^{Ω(n)}`.
-/

@[expose] public section

namespace Erdos408.TypeII

section
open Finset

/-- Splitting a tuple sum at coordinate `i`. -/
theorem sum_piFinset_succ_eq {M : Type*} [AddCommMonoid M] (S : Finset ℕ) {r : ℕ}
    (i : Fin <| r + 1) (G : (Fin (r + 1) → ℕ) → M) :
    ∑ m ∈ Fintype.piFinset fun _ : Fin <| r + 1 => S, G m =
      ∑ m₀ ∈ S, ∑ m' ∈ Fintype.piFinset fun _ : Fin r => S, G (i.insertNth m₀ m') := by
  have h := Finset.filter_piFinset_eq_map_insertNthEquiv (p := i)
    (fun _ : Fin <| r + 1 => S) fun _ => True
  simp only [filter_true] at h
  rw [h, sum_map, sum_product]
  rfl

/-- The product of `i.insertNth m₀ m'` is `m₀ ∏ m'`. -/
theorem prod_insertNth {r : ℕ} (i : Fin <| r + 1) (m₀ : ℕ) (m' : Fin r → ℕ) :
    ∏ k, (i.insertNth m₀ m' : Fin (r + 1) → ℕ) k = m₀ * ∏ k, m' k := by
  simp

/-- Telescoping a difference of products over tuples. -/
theorem sum_prod_sub_prod_eq (S : Finset ℕ) (Ψ A B : ℕ → ℝ) (r : ℕ) :
    ∑ m ∈ Fintype.piFinset fun _ : Fin <| r + 1 => S,
        Ψ (∏ k, m k) * (∏ k, A (m k) - ∏ k, B (m k)) =
      ∑ i : Fin (r + 1), ∑ m₀ ∈ S, ∑ m' ∈ Fintype.piFinset fun _ : Fin r => S,
        Ψ (m₀ * ∏ k, m' k) * (A m₀ - B m₀) *
          ∏ k, (if i.succAbove k < i then B else A) (m' k) := by
  -- the hybrid with `B` on the coordinates `< i`
  set H : ℕ → ℝ := fun i => ∑ m ∈ Fintype.piFinset fun _ : Fin <| r + 1 => S,
    Ψ (∏ k, m k) * ∏ k : Fin (r + 1), (if (k : ℕ) < i then B else A) (m k) with hH
  have h0 : H 0 = ∑ m ∈ Fintype.piFinset fun _ : Fin <| r + 1 => S,
      Ψ (∏ k, m k) * ∏ k, A (m k) := by simp [hH]
  have h1 : H (r + 1) = ∑ m ∈ Fintype.piFinset fun _ : Fin <| r + 1 => S,
      Ψ (∏ k, m k) * ∏ k, B (m k) := by
    simp only [hH]
    refine sum_congr rfl fun m _ => ?_
    congr 1
    exact prod_congr rfl fun k _ => by simp [k.isLt]
  have hstep : ∀ i : Fin <| r + 1, H i - H (i + 1) =
      ∑ m₀ ∈ S, ∑ m' ∈ Fintype.piFinset fun _ : Fin r => S,
        Ψ (m₀ * ∏ k, m' k) * (A m₀ - B m₀) *
          ∏ k, (if i.succAbove k < i then B else A) (m' k) := by
    intro i
    simp only [hH]
    rw [← sum_sub_distrib, sum_piFinset_succ_eq S i]
    refine sum_congr rfl fun m₀ _ => sum_congr rfl fun m' _ => ?_
    rw [prod_insertNth, Fin.prod_univ_succAbove _ i, Fin.prod_univ_succAbove _ i]
    simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, lt_irrefl,
      ite_false, lt_add_one, ite_true]
    have hsame : ∀ k : Fin r,
        (if ((i.succAbove k : Fin (r + 1)) : ℕ) < (i : ℕ) + 1 then B else A) =
          (if i.succAbove k < i then B else A) := by
      intro k
      have hne : i.succAbove k ≠ i := Fin.succAbove_ne i k
      have : ((i.succAbove k : Fin (r + 1)) : ℕ) < (i : ℕ) + 1 ↔ i.succAbove k < i := by
        rw [Fin.lt_def]
        constructor
        · omega
        · omega
      simp only [this]
    have hsame' : ∀ k : Fin r,
        (if ((i.succAbove k : Fin (r + 1)) : ℕ) < (i : ℕ) then B else A) =
          (if i.succAbove k < i then B else A) := by
      intro k
      simp only [Fin.lt_def]
    simp only [hsame, hsame']
    ring
  have hL : ∑ m ∈ Fintype.piFinset fun _ : Fin <| r + 1 => S,
      Ψ (∏ k, m k) * (∏ k, A (m k) - ∏ k, B (m k)) = H 0 - H (r + 1) := by
    rw [h0, h1, ← sum_sub_distrib]
    exact sum_congr rfl fun _ _ => mul_sub _ _ _
  rw [hL, ← Finset.sum_range_sub' H <| r + 1, ← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun i _ => ?_
  rw [← hstep i]

/-- The mass bound with a counting bound `∑_{a ≤ w} v_0(a) ≤ c w` on the first factor. -/
theorem sum_prod_le_mass_count {S : Finset ℕ} (hS : ∀ a ∈ S, 1 ≤ a) {r : ℕ}
    (v : Fin (r + 1) → ℕ → ℝ) (hv : ∀ k a, 0 ≤ v k a) {c : ℝ}
    (hc : ∀ w : ℝ, 0 ≤ w → ∑ a ∈ S, (if (a : ℝ) ≤ w then v 0 a else 0) ≤ c * w)
    {X : ℝ} (hX : 0 ≤ X) :
    ∑ m ∈ Fintype.piFinset fun _ : Fin <| r + 1 => S,
        (if ((∏ k, m k : ℕ) : ℝ) ≤ X then ∏ k, v k (m k) else 0) ≤
      c * X * ∏ k : Fin r, ∑ a ∈ S, v k.succ a / a := by
  rw [sum_piFinset_succ_eq S 0, sum_comm, prod_univ_sum, mul_sum]
  refine sum_le_sum fun m' hm' => ?_
  have hpos : ∀ k, (1 : ℝ) ≤ m' k := fun k => by
    exact_mod_cast hS _ <| Fintype.mem_piFinset.1 hm' k
  have hprodpos : (0 : ℝ) < ∏ k, (m' k : ℝ) := prod_pos fun k _ => by linarith [hpos k]
  have hterm : ∀ m₀ ∈ S,
      (if ((∏ k, (Fin.insertNth (0 : Fin (r + 1)) m₀ m' : Fin (r + 1) → ℕ) k : ℕ) : ℝ) ≤ X
        then ∏ k, v k ((Fin.insertNth (0 : Fin (r + 1)) m₀ m' : Fin (r + 1) → ℕ) k) else 0) =
        (∏ k : Fin r, v k.succ (m' k)) *
          (if (m₀ : ℝ) ≤ X / ∏ k, (m' k : ℝ) then v 0 m₀ else 0) := by
    intro m₀ _
    rw [prod_insertNth, Fin.prod_univ_succ]
    simp only [Fin.insertNth_zero', Fin.cons_zero, Fin.cons_succ]
    push_cast
    have hiff : (m₀ : ℝ) * ∏ i, (m' i : ℝ) ≤ X ↔ (m₀ : ℝ) ≤ X / ∏ k, (m' k : ℝ) :=
      le_div_iff₀ hprodpos |>.symm
    split_ifs with h1 h2 h2
    · ring
    · exact absurd (hiff.1 h1) h2
    · exact absurd (hiff.2 h2) h1
    · ring
  rw [sum_congr rfl hterm, ← mul_sum]
  exact le_of_le_of_eq (mul_le_mul_of_nonneg_left (hc _ <| div_nonneg hX hprodpos.le) <| prod_nonneg fun k _ => hv _ _) <| by
        rw [prod_div_distrib]
        field_simp

/-- Regrouping a tuple sum by the product. -/
theorem sum_piFinset_eq_sum_fiber {M : Type*} [AddCommMonoid M] (S : Finset ℕ) {r : ℕ}
    (G : ℕ → (Fin r → ℕ) → M) {T : Finset ℕ}
    (hT : ∀ m ∈ Fintype.piFinset fun _ : Fin r => S, ∏ k, m k ∈ T) :
    ∑ m ∈ Fintype.piFinset fun _ : Fin r => S, G (∏ k, m k) m =
      ∑ n ∈ T, ∑ m ∈ Fintype.piFinset fun _ : Fin r => S with ∏ k, m k = n, G n m := by
  rw [← sum_fiberwise_of_maps_to hT]
  exact sum_congr rfl fun n _ => sum_congr rfl fun m hm => by rw [mem_filter.1 hm |>.2]

/-- The ordered factorizations of `n` into `r` factors. -/
def factorizationTuples (r n : ℕ) : Finset (Fin r → ℕ) :=
  (Fintype.piFinset fun _ : Fin r => n.divisors).filter fun m => ∏ k, m k = n

/-- There are at most `r^{Ω(n)}` ordered factorizations of `n` into `r` factors. -/
theorem card_factorizationTuples_le (r : ℕ) {n : ℕ} (hn : n ≠ 0) :
    ((factorizationTuples r n).card : ℝ) ≤ cmul (fun _ => (r : ℝ)) n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  by_cases h1 : n = 1
  · subst h1
    rw [map_one]
    have : factorizationTuples r 1 ⊆ {fun _ => 1} := by
      intro m hm
      rw [mem_singleton]
      funext k
      have := Fintype.mem_piFinset.1 (mem_filter.1 hm).1 k
      simpa using this
    exact_mod_cast (card_le_card this).trans (card_singleton _).le
  have hc0 : 0 ≤ cmul (fun _ => (r : ℝ)) n := cmul_nonneg (fun _ _ => Nat.cast_nonneg r) n
  rcases Nat.eq_zero_or_pos r with hr | hr
  · subst hr
    have : factorizationTuples 0 n = ∅ := by
      refine filter_eq_empty_iff.2 fun m _ hm => h1 ?_
      rw [← hm]
      simp
    rw [this, card_empty, Nat.cast_zero]
    exact cmul_nonneg (fun _ _ => le_rfl) n
  have hp := Nat.minFac_prime h1
  set p := n.minFac with hpdef
  have hpn : p ∣ n := Nat.minFac_dvd n
  set n' := n / p with hn'def
  have hnn' : n = p * n' := (Nat.mul_div_cancel' hpn).symm
  have hn'0 : n' ≠ 0 := by
    intro h; rw [h, mul_zero] at hnn'; exact hn hnn'
  have hn'lt : n' < n := Nat.div_lt_self (Nat.pos_of_ne_zero hn) hp.one_lt
  classical
  -- the first factor divisible by `p`
  let idx : (Fin r → ℕ) → Fin r := fun m =>
    if h : (univ.filter fun k => p ∣ m k).Nonempty then
      (univ.filter fun k => p ∣ m k).min' h else ⟨0, hr⟩
  have hidx : ∀ m ∈ factorizationTuples r n, p ∣ m (idx m) := by
    intro m hm
    have hprod := (mem_filter.1 hm).2
    have : p ∣ ∏ k, m k := hprod ▸ hpn
    obtain ⟨k, -, hk⟩ := (Prime.dvd_finsetProd_iff hp.prime _).1 this
    have hne : (univ.filter fun k => p ∣ m k).Nonempty := ⟨k, mem_filter.2 ⟨mem_univ _, hk⟩⟩
    simp only [idx, hne, dite_true]
    exact (mem_filter.1 ((univ.filter fun k => p ∣ m k).min'_mem hne)).2
  let φ : (Fin r → ℕ) → Fin r × (Fin r → ℕ) := fun m =>
    (idx m, Function.update m (idx m) <| m (idx m) / p)
  have hmaps : ∀ m ∈ factorizationTuples r n,
      φ m ∈ (univ : Finset (Fin r)) ×ˢ factorizationTuples r n' := by
    intro m hm
    have hprod := (mem_filter.1 hm).2
    have hk := hidx m hm
    refine mem_product.2 ⟨mem_univ _, ?_⟩
    have hprod' : ∏ k, Function.update m (idx m) (m (idx m) / p) k = n' := by
      rw [Finset.prod_update_of_mem <| mem_univ _, sdiff_singleton_eq_erase]
      have h2 := Finset.mul_prod_erase univ m <| mem_univ <| idx m
      rw [hprod] at h2
      obtain ⟨c, hc⟩ := hk
      rw [hc, Nat.mul_div_cancel_left _ hp.pos]
      rw [hc, mul_assoc] at h2
      rw [hn'def, ← h2, Nat.mul_div_cancel_left _ hp.pos]
    refine mem_filter.2 ⟨Fintype.mem_piFinset.2 fun k => ?_, hprod'⟩
    rw [Nat.mem_divisors]
    exact ⟨hprod' ▸ Finset.dvd_prod_of_mem _ (mem_univ k), hn'0⟩
  have hinj : Set.InjOn φ <| factorizationTuples r n := by
    intro m hm m' hm' h
    simp only [φ, Prod.mk.injEq] at h
    obtain ⟨hidx', hupd⟩ := h
    have hk := hidx m hm
    have hk' := hidx m' hm'
    funext k
    by_cases hkk : k = idx m
    · subst hkk
      have := congrFun hupd <| idx m
      rw [Function.update_self, ← hidx', Function.update_self] at this
      have hk'' : p ∣ m' (idx m) := by rw [hidx']; exact hk'
      rw [← Nat.div_mul_cancel hk, ← Nat.div_mul_cancel hk'', this]
    · have := congrFun hupd k
      have hkk' : k ≠ idx m' := hidx' ▸ hkk
      rw [Function.update_of_ne hkk, Function.update_of_ne hkk'] at this
      exact this
  have hcard := card_le_card_of_injOn φ (fun m hm => hmaps m hm) hinj
  rw [card_product, card_univ, Fintype.card_fin] at hcard
  have hih := ih n' hn'lt hn'0
  calc ((factorizationTuples r n).card : ℝ) ≤ r * (factorizationTuples r n').card := by
        exact_mod_cast hcard
    _ ≤ r * cmul (fun _ => (r : ℝ)) n' := by gcongr
    _ = cmul (fun _ => (r : ℝ)) n := by
        rw [hnn', map_mul, cmul_prime _ hp]

end

/-!
# The companion coefficient and its moments

For a family `v_k` of prime or proxy weights, the companion is
`β(n) = ∑_{m_1 ⋯ m_r = n} ∏ v_k(m_k)`. Since `v_k ≤ g_j` and `g_j` is completely
multiplicative, `β(n) ≤ g_j(n) r^{Ω(n)}`, and for every completely multiplicative `G ≥ 0`

  `∑_n β(n) G(n) ≤ ∏_k ∑_m v_k(m) G(m)`.

With `G(n) = 1/n` and `G(n) = g_j(n) r^{Ω(n)}/n` this gives the log density and, since
`β² ≤ β g_j r^Ω`, the mean square of the companion. The single-factor sums are bounded by
the Euler products of `Erdos408.Extraction.TypeII.ProxySums`, using `∏_{p ≤ Y}(1 - 1/p) γ L ≥ 1`
to absorb the proxy normalization.
-/

section
open Finset

section
variable (S : Finset ℕ) {r : ℕ}

/-- The companion `β(n) = ∑_{m_1 ⋯ m_r = n} ∏ v_k(m_k)` over `m ∈ S^r`. -/
noncomputable def tupleWeight (v : Fin r → ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ m ∈ Fintype.piFinset fun _ : Fin r => S with ∏ k, m k = n, ∏ k, v k (m k)

variable {v : Fin r → ℕ → ℝ} (hv : ∀ k m, 0 ≤ v k m)
include hv

theorem tupleWeight_nonneg (n : ℕ) : 0 ≤ tupleWeight S v n :=
  sum_nonneg fun _ _ => prod_nonneg fun _ _ => hv _ _

/-- `∑_{n ∈ T} β(n) G(n) ≤ ∏_k ∑_{m ∈ S} v_k(m) G(m)` for `G = cmul l ≥ 0`. -/
theorem sum_tupleWeight_mul_le {l : ℕ → ℝ} (hl : ∀ p, p.Prime → 0 ≤ l p) (T : Finset ℕ) :
    ∑ n ∈ T, tupleWeight S v n * cmul l n ≤ ∏ k, ∑ m ∈ S, v k m * cmul l m := by
  rw [prod_univ_sum]
  unfold tupleWeight
  simp only [sum_mul]
  have h : ∑ n ∈ T, ∑ m ∈ Fintype.piFinset fun _ : Fin r => S with ∏ k, m k = n,
      (∏ k, v k (m k)) * cmul l n =
      ∑ m ∈ Fintype.piFinset (fun _ : Fin r => S) |>.filter (∏ k, · k ∈ T),
        ∏ k, v k (m k) * cmul l (m k) := by
    rw [← sum_fiberwise_of_maps_to (s := Fintype.piFinset (fun _ : Fin r => S) |>.filter
      (∏ k, · k ∈ T)) (t := T) (g := fun m => ∏ k, m k)
      fun m hm => mem_filter.1 hm |>.2]
    refine sum_congr rfl fun n hn => ?_
    rw [filter_filter]
    refine (sum_congr ?_ fun m hm => ?_)
    · grind
    · rw [mem_filter.1 hm |>.2.2.symm, map_prod, prod_mul_distrib]
  rw [h]
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun m _ _ =>
    prod_nonneg fun k _ => mul_nonneg (hv _ _) <| cmul_nonneg hl _

end

/-- `β(n) ≤ g_j(n) r^{Ω(n)}` when every `v_k ≤ g_j` on positive integers. -/
theorem tupleWeight_le {x : ℝ} {j : ℕ} {S : Finset ℕ} (hS : ∀ m ∈ S, 1 ≤ m) {r : ℕ}
    {v : Fin r → ℕ → ℝ} (hv : ∀ k m, 0 ≤ v k m) (hvg : ∀ k m, 1 ≤ m → v k m ≤ dampedWeight x j m)
    {n : ℕ} (hn : n ≠ 0) :
    tupleWeight S v n ≤ dampedWeight x j n * cmul (fun _ => (r : ℝ)) n := by
  unfold tupleWeight
  have hsub : (Fintype.piFinset fun _ : Fin r => S).filter (∏ k, · k = n) ⊆
      factorizationTuples r n := by
    intro m hm
    obtain ⟨hmS, hprod⟩ := mem_filter.1 hm
    refine mem_filter.2 ⟨Fintype.mem_piFinset.2 fun k => Nat.mem_divisors.2
      ⟨hprod ▸ Finset.dvd_prod_of_mem _ (mem_univ k), hn⟩, hprod⟩
  have hterm : ∀ m ∈ Fintype.piFinset (fun _ : Fin r => S) |>.filter (∏ k, · k = n),
      ∏ k, v k (m k) ≤ dampedWeight x j n := by
    intro m hm
    obtain ⟨hmS, hprod⟩ := mem_filter.1 hm
    have hpos : ∀ k, 1 ≤ m k := fun k => hS _ <| Fintype.mem_piFinset.1 hmS k
    exact le_of_le_of_eq (prod_le_prod₀ (fun k _ => hv _ _) fun k _ => hvg k _ <| hpos k) <| by
          rw [← hprod, dampedWeight_eq_cmul x j <| prod_ne_zero_iff.2 fun k _ => by
            have := hpos k; omega, map_prod]
          exact prod_congr rfl fun k _ => dampedWeight_eq_cmul x j (n := m k) <| by
            have := hpos k; omega
  calc _ ≤ dampedWeight x j n *
          (Fintype.piFinset (fun _ : Fin r => S) |>.filter fun m => ∏ k, m k = n).card :=
      le_of_le_of_eq (sum_le_sum hterm) <| by
        rw [sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ _ := by
        have := dampedWeight_nonneg x j n
        gcongr
    _ ≤ _ :=
        mul_le_mul_of_nonneg_left (card_factorizationTuples_le r hn)
          <| dampedWeight_nonneg x j n

/-- The companion vanishes unless `n` is a product of points where the weights are nonzero. -/
theorem exists_of_tupleWeight_ne_zero (S : Finset ℕ) {r : ℕ} {v : Fin r → ℕ → ℝ} {n : ℕ}
    (h : tupleWeight S v n ≠ 0) :
    ∃ m : Fin r → ℕ, (∀ k, m k ∈ S) ∧ ∏ k, m k = n ∧ ∀ k, v k (m k) ≠ 0 := by
  obtain ⟨m, hm, hne⟩ := exists_ne_zero_of_sum_ne_zero h
  obtain ⟨hmS, hprod⟩ := mem_filter.1 hm
  exact ⟨m, Fintype.mem_piFinset.1 hmS, hprod, fun k hk => hne <| prod_eq_zero (mem_univ k) hk⟩

/-! ### Single-factor sums -/

section
variable (x γ : ℝ) (m : ℕ)

/-- The prime weight `[m prime, m > x^γ]`. -/
noncomputable def primeWeight : ℝ :=
  if m.Prime ∧ x ^ γ < m then 1 else 0

theorem primeWeight_nonneg : 0 ≤ primeWeight x γ m := by
  unfold primeWeight; split_ifs <;> norm_num

theorem primeWeight_le_one : primeWeight x γ m ≤ 1 := by
  unfold primeWeight; split_ifs <;> norm_num

end

section Factor
variable {x γ : ℝ} {j : ℕ}

/-- The prime weight is at most `g_j` once `Y ≤ x^γ`. -/
theorem primeWeight_le_dampedWeight (hL : 1 ≤ Real.log x)
    (hYP : Real.exp (Real.log x ^ᵣ (45 / 100)) < proxyCutoff x)
    (hYγ : proxyCutoff x ≤ x ^ γ) (m : ℕ) : primeWeight x γ m ≤ dampedWeight x j m := by
  unfold primeWeight
  split_ifs with h
  · rw [dampedWeight_prime hL hYP h.1 <| lt_of_le_of_lt hYγ h.2]
  · exact dampedWeight_nonneg x j m

/-- The unstripped proxy is at most `g_j` once `∏_{p ≤ Y} (1 - 1/p) γ L ≥ 1`. -/
theorem unstrippedProxy_le_dampedWeight (hx : 1 < x) (hL : 1 ≤ Real.log x) (hγ : 0 < γ)
    (hj : 1 ≤ j)
    (hY : 1 ≤ (∏ p ∈ primesIcc 2 <| proxyCutoff x, (1 - (1 : ℝ) / p)) * (γ * Real.log x))
    (m : ℕ) : unstrippedProxy x γ j m ≤ dampedWeight x j m := by
  obtain ⟨-, h1⟩ := unstrippedProxy_le hx hL hγ hj m
  refine h1.trans ?_
  obtain ⟨-, hPiD⟩ := prod_le_dampedDensity hL hj
  have hγL : 0 < γ * Real.log x := by positivity
  have hg := dampedWeight_nonneg x j m
  have hD1 :=
    hY.trans <| mul_le_mul_of_nonneg_right hPiD hγL.le
  have hite : (if x ^ γ < m then dampedWeight x j m else 0) ≤ dampedWeight x j m := by
    split_ifs <;> linarith
  exact le_trans (div_le_self (by split_ifs <;> linarith) hD1)
    hite

/-- `∑_{m ≤ N} [m prime, m > x^γ] ρ/m = ρ ∑_{x^γ < p ≤ N} 1/p`. -/
theorem sum_primeWeight_le (hL : 1 ≤ Real.log x)
    (hYP : Real.exp (Real.log x ^ᵣ (45 / 100)) < proxyCutoff x)
    (hYγ : proxyCutoff x ≤ x ^ γ) (N : ℕ) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    ∑ m ∈ Icc 1 N, primeWeight x γ m * cmul (fun p => proxyLoc x j p * ρ / p) m ≤
      ρ * ∑ p ∈ primesIoc (x ^ γ) N, (1 : ℝ) / p := by
  rw [mul_sum]
  have hsub : (Icc 1 N).filter (fun m : ℕ => m.Prime ∧ x ^ γ < m) ⊆ primesIoc (x ^ γ) N := by
    intro m hm
    obtain ⟨hmI, hp, hlt⟩ := mem_filter.1 hm
    exact mem_primesIoc.2 ⟨hp, hlt, by exact_mod_cast mem_Icc.1 hmI |>.2⟩
  exact le_of_eq_of_le (by
        rw [sum_filter]
        refine sum_congr rfl fun m _ => ?_
        unfold primeWeight
        split_ifs with h
        · rw [one_mul, cmul_prime _ h.1,
            proxyLoc_of_gt hL hYP <| lt_of_le_of_lt hYγ h.2]
          ring
        simp)
    <| sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity

/-- `∑_{m ≤ N} [m prime, m > x^γ] / m = ∑_{x^γ < p ≤ N} 1/p`. -/
theorem sum_primeWeight_div_le (N : ℕ) :
    ∑ m ∈ Icc 1 N, primeWeight x γ m * cmul (fun p => (p : ℝ)⁻¹) m ≤
      ∑ p ∈ primesIoc (x ^ γ) N, (1 : ℝ) / p := by
  have hsub : (Icc 1 N).filter (fun m : ℕ => m.Prime ∧ x ^ γ < m) ⊆ primesIoc (x ^ γ) N := by
    intro m hm
    obtain ⟨hmI, hp, hlt⟩ := mem_filter.1 hm
    exact mem_primesIoc.2 ⟨hp, hlt, by exact_mod_cast mem_Icc.1 hmI |>.2⟩
  exact le_of_eq_of_le (by
        rw [sum_filter]
        refine sum_congr rfl fun m _ => ?_
        unfold primeWeight
        split_ifs with h
        · rw [one_mul, cmul_prime _ h.1, one_div]
        simp)
    <| sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity

variable (hx : 1 < x) (hL : 1 ≤ Real.log x) (hγ : 0 < γ) (hj : 1 ≤ j)
  (hY : 1 ≤ (∏ p ∈ primesIcc 2 <| proxyCutoff x, (1 - (1 : ℝ) / p)) * (γ * Real.log x))
  (hYP : Real.exp (Real.log x ^ᵣ (45 / 100)) < proxyCutoff x) {N : ℕ}
  (hYN : proxyCutoff x ≤ N)
include hx hL hγ hj hY hYP hYN

/-- `∑_{m ≤ N} a_j^0(m)/m ≤ ∏_{Y < p ≤ N} (1 - 1/p)⁻¹`. -/
theorem sum_unstrippedProxy_div_le :
    ∑ m ∈ Icc 1 N, unstrippedProxy x γ j m * cmul (fun p => (p : ℝ)⁻¹) m ≤
      ∏ p ∈ primesIoc (proxyCutoff x) N, (1 - (1 : ℝ) / p)⁻¹ := by
  obtain ⟨hPi, hPiD⟩ := prod_le_dampedDensity hL hj
  have hD := dampedDensity_pos hL hj
  set ν := (dampedDensity x j * (γ * Real.log x))⁻¹ with hν
  have hterm : ∀ m ∈ Icc 1 N, unstrippedProxy x γ j m * cmul (fun p => (p : ℝ)⁻¹) m ≤
      ν * (dampedWeight x j m / m) := by
    intro m hm
    have hm0 : m ≠ 0 := by have := mem_Icc.1 hm |>.1; omega
    rw [cmul_inv hm0]
    obtain ⟨h0, h1⟩ := unstrippedProxy_le hx hL hγ hj m
    calc _
        ≤ dampedWeight x j m / (dampedDensity x j * (γ * Real.log x)) * (m : ℝ)⁻¹ := by
          gcongr
          exact h1.trans <| div_le_div_of_nonneg_right (by
            have := dampedWeight_nonneg x j m; split_ifs <;> linarith) <| by positivity
      _ = _ := by ring
  have hsum := sum_dampedWeight_div_le hL hYP hYN hj
  have hPP : 0 ≤ ∏ p ∈ primesIoc (proxyCutoff x) N, (1 - (1 : ℝ) / p)⁻¹ :=
    prod_nonneg fun p hp => by
      have : (2 : ℝ) ≤ p := by exact_mod_cast mem_primesIoc.1 hp |>.1.two_le
      rw [inv_nonneg, sub_nonneg, div_le_one <| by linarith]; linarith
  calc _ ≤ ν * ∑ m ∈ Icc 1 N, dampedWeight x j m / m :=
      le_of_le_of_eq (sum_le_sum hterm) (mul_sum _ _ _).symm
    _ ≤ _ :=
        mul_le_mul_of_nonneg_left hsum <| by positivity
    _ ≤ ∏ p ∈ primesIoc (proxyCutoff x) N, (1 - (1 : ℝ) / p)⁻¹ :=
      le_of_eq_of_le (by
        have hPc : 0 < ∏ p ∈ candidatePrimes x, (1 - (j : ℝ)⁻¹ / p)⁻¹ := by
          have := hD; unfold dampedDensity at this
          exact pos_of_mul_pos_right this hPi.le
        have key : ∀ a b c d : ℝ, b ≠ 0 → (a * b * c)⁻¹ * (b * d) = d / (a * c) := by
          intro a b c d hb
          rw [div_eq_mul_inv, mul_inv, mul_inv, mul_inv]
          field_simp
        exact key _ _ _ _ hPc.ne') <| div_le_self hPP hY

/-- `∑_{m ≤ N} a_j^0(m) g_j(m) r^{Ω(m)}/m ≤ ∏_{Y < p ≤ N} (1 - r/p)⁻¹` for `r ≤ j`. -/
theorem sum_unstrippedProxy_sq_le {r : ℝ} (hr : 0 ≤ r) (hrj : r ≤ j) (hrY : r < proxyCutoff x) :
    ∑ m ∈ Icc 1 N, unstrippedProxy x γ j m * cmul (fun p => proxyLoc x j p * r / p) m ≤
      ∏ p ∈ primesIoc (proxyCutoff x) N, (1 - r / p)⁻¹ := by
  obtain ⟨hPi, hPiD⟩ := prod_le_dampedDensity hL hj
  have hD := dampedDensity_pos hL hj
  have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hj
  set ν := (dampedDensity x j * (γ * Real.log x))⁻¹ with hν
  have hterm : ∀ m ∈ Icc 1 N, unstrippedProxy x γ j m * cmul (fun p => proxyLoc x j p * r / p) m ≤
      ν * (dampedWeight x j m ^ 2 * cmul (fun _ => r) m / m) := by
    intro m hm
    have hm0 : m ≠ 0 := by have := mem_Icc.1 hm |>.1; omega
    rw [show cmul (fun p => proxyLoc x j p * r / p) m =
        dampedWeight x j m * cmul (fun _ => r) m / m by
      rw [← cmul_div hm0, cmul_mul_loc, dampedWeight_eq_cmul x j hm0]]
    obtain ⟨h0, h1⟩ := unstrippedProxy_le hx hL hγ hj m
    have hite : (if x ^ γ < m then dampedWeight x j m else 0) ≤ dampedWeight x j m := by
      have := dampedWeight_nonneg x j m; split_ifs <;> linarith
    have hnn : 0 ≤ dampedWeight x j m * cmul (fun _ => r) m / m :=
      div_nonneg (mul_nonneg (dampedWeight_nonneg x j m) <| cmul_nonneg (fun _ _ => hr) m)
        <| Nat.cast_nonneg m
    calc _
        ≤ dampedWeight x j m / (dampedDensity x j * (γ * Real.log x)) *
            (dampedWeight x j m * cmul (fun _ => r) m / m) := by
          gcongr
          exact h1.trans <| div_le_div_of_nonneg_right hite <| by positivity
      _ = _ := by ring
  have hsum := sum_dampedWeight_sq_div_le hL hYP hYN hj hr hrj hrY
  have hPP : 0 ≤ ∏ p ∈ primesIoc (proxyCutoff x) N, (1 - r / p)⁻¹ :=
    prod_nonneg fun p hp => by
      have := mem_primesIoc.1 hp |>.2.1
      rw [inv_nonneg, sub_nonneg, div_le_one <| by linarith]; linarith
  -- `Π_P(r t²) ≤ Π_P(t)`
  have hPc : ∏ p ∈ candidatePrimes x, (1 - r * ((j : ℝ)⁻¹) ^ 2 / p)⁻¹ ≤
      ∏ p ∈ candidatePrimes x, (1 - (j : ℝ)⁻¹ / p)⁻¹ := by
    refine prod_le_prod₀ (fun p hp => ?_) fun p hp => ?_
    · have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast mem_candidatePrimes hL hp |>.1.two_le
      have : r * ((j : ℝ)⁻¹) ^ 2 ≤ 1 := by
        rw [sq, ← mul_assoc]
        have : r * (j : ℝ)⁻¹ ≤ 1 := by rw [← div_eq_mul_inv, div_le_one <| by linarith]; exact hrj
        have := inv_le_one_of_one_le₀ hj'
        nlinarith [inv_nonneg.2 (show (0 : ℝ) ≤ j by linarith)]
      rw [inv_nonneg, sub_nonneg, div_le_one <| by linarith]; linarith
    · have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast mem_candidatePrimes hL hp |>.1.two_le
      have ht := inv_le_one_of_one_le₀ hj'
      have ht0 : 0 ≤ (j : ℝ)⁻¹ := by positivity
      have hrt : r * ((j : ℝ)⁻¹) ^ 2 ≤ (j : ℝ)⁻¹ := by
        rw [sq, ← mul_assoc]
        have : r * (j : ℝ)⁻¹ ≤ 1 := by rw [← div_eq_mul_inv, div_le_one <| by linarith]; exact hrj
        nlinarith
      apply inv_anti₀ <| by
        rw [sub_pos, div_lt_one <| by linarith]; linarith
      have : r * ((j : ℝ)⁻¹) ^ 2 / p ≤ (j : ℝ)⁻¹ / p :=
        div_le_div_of_nonneg_right hrt <| by linarith
      linarith
  have hPcpos : 0 < ∏ p ∈ candidatePrimes x, (1 - (j : ℝ)⁻¹ / p)⁻¹ := by
    have := hD; unfold dampedDensity at this
    exact pos_of_mul_pos_right this hPi.le
  calc _ ≤ ν * ∑ m ∈ Icc 1 N, dampedWeight x j m ^ 2 * cmul (fun _ => r) m / m :=
      le_of_le_of_eq (sum_le_sum hterm) (mul_sum _ _ _).symm
    _ ≤ ν * ((∏ p ∈ candidatePrimes x, (1 - (j : ℝ)⁻¹ / p)⁻¹) *
          ∏ p ∈ primesIoc (proxyCutoff x) N, (1 - r / p)⁻¹) :=
      le_trans (mul_le_mul_of_nonneg_left hsum <| by positivity) <| by gcongr
    _ ≤ ∏ p ∈ primesIoc (proxyCutoff x) N, (1 - r / p)⁻¹ :=
      le_of_eq_of_le (by
        have key : ∀ a b c d : ℝ, b ≠ 0 → (a * b * c)⁻¹ * (b * d) = d / (a * c) := by
          intro a b c d hb
          rw [div_eq_mul_inv, mul_inv, mul_inv, mul_inv]
          field_simp
        exact key _ _ _ _ hPcpos.ne') <| div_le_self hPP hY

end Factor

end

/-!
# Regrouping the replacement sum

Generic identities and bounds for the double sum `∑_{m₀, n ≤ M} Ψ(m₀ n) α(m₀) β(n)` of one
telescoping step.

* Regrouping the companion factors by their product `n`.
* The clipped tail: if `|Ψ| ≤ S` vanishes above `M`, `|α| ≤ 1` and `0 ≤ β_t ≤ β h / B`, the
  tail is at most `S (M / B) ∑_{n ≤ M} β(n) h(n) / n`.
* The geometric grid `λ_a`: a sum over `[1, M]` of a function vanishing on `[1, λ_0]` and
  above `M` splits into the sums over the cells `(⌊λ_a⌋, ⌊λ_{a+1}⌋]`.
-/

open Finset

/-- Regrouping the companion factors of a telescoping step by their product. -/
theorem sum_tuple_eq_sum_fiber {M r : ℕ} (hr : 1 ≤ r) (Ψ : ℕ → ℝ)
    (hΨ : ∀ h, M < h → Ψ h = 0) (α : ℕ → ℝ) (v : Fin r → ℕ → ℝ) :
    ∑ m₀ ∈ Icc 1 M, ∑ m' ∈ Fintype.piFinset fun _ : Fin r => Icc 1 M,
        Ψ (m₀ * ∏ k, m' k) * α m₀ * ∏ k, v k (m' k) =
      ∑ m₀ ∈ Icc 1 M, ∑ n ∈ Icc 1 M, Ψ (m₀ * n) * α m₀ * tupleWeight (Icc 1 M) v n := by
  refine sum_congr rfl fun m₀ hm₀ => ?_
  have hm₀1 := mem_Icc.1 hm₀ |>.1
  have hT : ∀ m ∈ Fintype.piFinset fun _ : Fin r => Icc 1 M, ∏ k, m k ∈ Icc 1 (M ^ r) := by
    intro m hm
    have hk : ∀ k, m k ∈ Icc 1 M := Fintype.mem_piFinset.1 hm
    refine mem_Icc.2 ⟨Finset.one_le_prod fun k _ => mem_Icc.1 (hk k) |>.1, ?_⟩
    exact le_of_le_of_eq (prod_le_prod fun k _ => mem_Icc.1 (hk k) |>.2) <| by simp
  rw [sum_piFinset_eq_sum_fiber (Icc 1 M) (fun n m' => Ψ (m₀ * n) * α m₀ * ∏ k, v k (m' k)) hT]
  simp only [← mul_sum]
  unfold tupleWeight
  symm
  refine sum_subset (fun n hn => ?_) fun n hn hnM => ?_
  · obtain ⟨h1, h2⟩ := mem_Icc.1 hn
    refine mem_Icc.2 ⟨h1, h2.trans ?_⟩
    bound
  · have : M < n := by
      by_contra h
      exact hnM <| mem_Icc.2 ⟨mem_Icc.1 hn |>.1, by omega⟩
    rw [hΨ _ <| lt_of_lt_of_le this <| Nat.le_mul_of_pos_left n hm₀1, zero_mul, zero_mul]

/-- The clipped tail of a telescoping step. -/
theorem abs_sum_tail_le {M : ℕ} (Ψ α βt β h : ℕ → ℝ) {S B : ℝ} (hB : 0 < B)
    (hΨ0 : ∀ n, M < n → Ψ n = 0) (hΨ : ∀ n, |Ψ n| ≤ S) (hα : ∀ m, |α m| ≤ 1)
    (hβt : ∀ n, 0 ≤ βt n ∧ βt n ≤ β n * h n / B) :
    |∑ m₀ ∈ Icc 1 M, ∑ n ∈ Icc 1 M, Ψ (m₀ * n) * α m₀ * βt n| ≤
      S * (M / B) * ∑ n ∈ Icc 1 M, β n * h n / n := by
  have hS : 0 ≤ S := abs_nonneg _ |>.trans <| hΨ 0
  have hcount : ∀ n ∈ Icc 1 M, ∑ m₀ ∈ Icc 1 M, |Ψ <| m₀ * n| ≤ S * (M / n) := by
    intro n hn
    have hn1 : 1 ≤ n := mem_Icc.1 hn |>.1
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
    have hsub : ∑ m₀ ∈ Icc 1 M, |Ψ <| m₀ * n| = ∑ m₀ ∈ Icc 1 <| M / n, |Ψ <| m₀ * n| := by
      symm
      refine sum_subset (fun m hm => ?_) fun m hm hmn => ?_
      · obtain ⟨h1, h2⟩ := mem_Icc.1 hm
        exact mem_Icc.2 ⟨h1, h2.trans <| Nat.div_le_self M n⟩
      · have h1 := mem_Icc.1 hm |>.1
        have : M / n < m := by
          by_contra h
          exact hmn <| mem_Icc.2 ⟨h1, by omega⟩
        have : M < m * n := by
          rw [Nat.div_lt_iff_lt_mul <| by omega] at this
          exact this
        rw [hΨ0 _ this, abs_zero]
    rw [hsub]
    calc ∑ m₀ ∈ Icc 1 <| M / n, |Ψ <| m₀ * n| ≤ ∑ _m₀ ∈ Icc 1 <| M / n, S :=
          sum_le_sum fun _ _ => hΨ _
      _ = S * (M / n : ℕ) := by rw [sum_const, Nat.card_Icc, nsmul_eq_mul]; simp [mul_comm]
      _ ≤ S * (M / n) := mul_le_mul_of_nonneg_left Nat.cast_div_le hS
  calc |∑ m₀ ∈ Icc 1 M, ∑ n ∈ Icc 1 M, Ψ (m₀ * n) * α m₀ * βt n|
      ≤ ∑ m₀ ∈ Icc 1 M, ∑ n ∈ Icc 1 M, |Ψ <| m₀ * n| * βt n := by
        refine abs_sum_le_sum_abs _ _ |>.trans <| sum_le_sum fun m₀ _ => ?_
        refine abs_sum_le_sum_abs _ _ |>.trans <| sum_le_sum fun n _ => ?_
        rw [abs_mul, abs_mul, abs_of_nonneg (hβt n).1, mul_comm |Ψ _| |α m₀|, mul_assoc]
        exact mul_le_of_le_one_left (mul_nonneg (abs_nonneg _) (hβt n).1) <| hα m₀
    _ = ∑ n ∈ Icc 1 M, βt n * ∑ m₀ ∈ Icc 1 M, |Ψ <| m₀ * n| := by
        rw [sum_comm]
        exact sum_congr rfl fun n _ => by rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
    _ ≤ ∑ n ∈ Icc 1 M, β n * h n / B * (S * (M / n)) := by
        refine sum_le_sum fun n hn => ?_
        exact mul_le_mul (hβt n).2 (hcount n hn) (sum_nonneg fun _ _ => abs_nonneg _)
          <| hβt n |>.1.trans (hβt n).2
    _ = S * (M / B) * ∑ n ∈ Icc 1 M, β n * h n / n := by
        rw [mul_sum]
        refine sum_congr rfl fun n hn => ?_
        have : (n : ℝ) ≠ 0 := by have := mem_Icc.1 hn |>.1; positivity
        field_simp

variable {R : Type*} [AddCommMonoid R] (f : ℕ → R) (lam : ℕ → ℝ)
  (hmono : ∀ a, lam a ≤ lam (a + 1))
include hmono

/-- Consecutive cells `(⌊λ_a⌋, ⌊λ_{a+1}⌋]` add up to `(⌊λ_0⌋, ⌊λ_A⌋]`. -/
theorem sum_cells_eq (A : ℕ) :
    ∑ a ∈ range A, ∑ m ∈ Ioc ⌊lam a⌋₊ ⌊lam (a + 1)⌋₊, f m =
      ∑ m ∈ Ioc ⌊lam 0⌋₊ ⌊lam A⌋₊, f m := by
  induction A with
  | zero => simp
  | succ A ih =>
    rw [sum_range_succ, ih]
    exact sum_Ioc_consecutive f (Nat.floor_le_floor <| monotone_nat_of_le_succ hmono <| Nat.zero_le A) <| Nat.floor_le_floor <| hmono A

/-- A sum over `[1, M]` of a function vanishing on `[1, λ_0]` and above `M` is the sum over
the cells of a grid reaching `M`. -/
theorem sum_Icc_eq_sum_cells (h0 : 0 ≤ lam 0) {M A : ℕ} (hA : (M : ℝ) ≤ lam A)
    (hlow : ∀ m : ℕ, 1 ≤ m → (m : ℝ) ≤ lam 0 → f m = 0) (hhigh : ∀ m, M < m → f m = 0) :
    ∑ m ∈ Icc 1 M, f m = ∑ a ∈ range A, ∑ m ∈ Ioc ⌊lam a⌋₊ ⌊lam (a + 1)⌋₊, f m := by
  rw [sum_cells_eq f lam hmono A]
  have hMA := Nat.le_floor hA
  have e1 : ∑ m ∈ Icc 1 M, f m = ∑ m ∈ Ioc 0 ⌊lam A⌋₊, f m := by
    refine sum_subset (fun m hm => ?_) fun m hm hmM => ?_
    · grind
    · grind
  have e2 : ∑ m ∈ Ioc ⌊lam 0⌋₊ ⌊lam A⌋₊, f m = ∑ m ∈ Ioc 0 ⌊lam A⌋₊, f m := by
    refine sum_subset (fun m hm => ?_) fun m hm hm0 => ?_
    · grind
    · obtain ⟨h1, h2⟩ := mem_Ioc.1 hm
      exact hlow m h1 <| Nat.le_floor_iff h0 |>.1 <| by
        by_contra h
        exact hm0 <| mem_Ioc.2 ⟨by omega, h2⟩
  rw [e1, e2]

end Erdos408.TypeII
