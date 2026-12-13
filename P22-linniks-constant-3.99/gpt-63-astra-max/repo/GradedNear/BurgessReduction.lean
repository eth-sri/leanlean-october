module

public import GradedNear.Defs

/-!
# Burgess's bound: from the printed primitive statement to all non-principal characters

`GradedNear.BurgessBound` (in `GradedNear/Defs.lean`) is Burgess's bound with `r = 3` for every
non-principal Dirichlet character and every `N ≥ 0`. The printed source, [HB, Lemma 2.1, p. 7],
states it for primitive characters and `N ≥ 1` only. `BurgessPrimitive` (in `GradedNear/Defs.lean`)
states the printed form, and this file proves `BurgessPrimitive → BurgessBound`
(`burgessBound_of_primitive`), so that the hypothesis is a statement matching the print.

The reduction is the standard one. If `χ` mod `q` is induced by the primitive `χ*` mod `q*`, then
`χ(n) = χ*(n)` for `(n, q) = 1` and `χ(n) = 0` otherwise, and Möbius inversion gives
`Σ_{N < n ≤ N+H} χ(n) = Σ_{d ∣ q} μ(d) χ*(d) Σ_{⌊N/d⌋ < m ≤ ⌊(N+H)/d⌋} χ*(m)`.
Each inner sum has length at most `H`; complete periods of `χ*` are removed (they vanish since
`χ* ≠ 1`) and the interval is shifted by `q*`, which lands in the printed range `N ≥ 1`,
`1 ≤ H ≤ q*`. Finally `q* ≤ q` and the number of squarefree divisors costs
`2^ω(q) ≪_ε q^ε` (by splitting the prime factors at a fixed cutoff).

References: [HB] D. R. Heath-Brown, *Zero-free regions for Dirichlet L-functions, and the least
prime in an arithmetic progression*, Proc. London Math. Soc. (3) 64 (1992) 265–338 (Lemma 2.1 is on
p. 7 of the preprint `literature/heath-brown-1992-zero-free-regions-and-least-prime.pdf`).
-/

open Finset
open scoped ArithmeticFunction.Moebius Fin.CommRing

namespace GradedNear

open Real Filter

/-- Bound an interval sum over multiples of `d`. Remove complete periods and
shift by one period to enforce `1 ≤ N`. Used both in Möbius inversion and
in opening the Selberg square. -/
public lemma burgess_multiples {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1)
    {C r : ℝ}
    (h : ∀ N H, 1 ≤ N → BurgessAt q χ N H (C*r)) (hr : 0 ≤ r)
    {a b d : ℕ} (hd : 0 < d) {x : ℝ} (hx : ((b/d - a/d : ℕ) : ℝ) ≤ x) :
    ‖∑ n ∈ (Ioc a b).filter (d ∣ ·), χ n‖ ≤ |C| * r * x ^ᵣ (2 / 3) := by
  have e : (Ioc a b).filter (d ∣ ·) = (Ioc (a/d) (b/d)).image (· * d) := by
    ext n
    simp [Nat.div_lt_iff_lt_mul hd, Nat.le_div_iff_mul_le hd, dvd_def, mul_comm d, ← exists_and_left]
    exact exists_congr fun _ => by grind
  rw [e, sum_image (mul_left_injective₀ hd.ne').injOn]
  simp only [Nat.cast_mul, map_mul, ← sum_mul, norm_mul]
  grw [χ.norm_le_one, mul_one]
  have hq := NeZero.pos q
  have zero (N : ℕ) : ∑ n ∈ Ioc N (N + q), χ n = 0 := by
    rw [← Ico_add_one_add_one_eq_Ioc, sum_Ico_eq_sum_range,
      Nat.add_sub_add_right, Nat.add_sub_cancel_left, ← Fin.sum_univ_eq_sum_range,
      ← MulChar.sum_eq_zero_of_ne_one hχ]
    refine Fintype.sum_equiv ((ZMod.finEquiv q).toEquiv.trans (Equiv.addLeft (N+1))) _ _ fun i => ?_
    simp [add_assoc]; rw [← map_natCast (ZMod.finEquiv q) i.val, Fin.cast_val_eq_self]
  generalize a/d = i, b/d = j at hx ⊢
  induction j using Nat.strong_induction_on with
  | h j ih =>
    rcases le_or_gt j i with hj|hj
    · simp [Ioc_eq_empty_of_le hj]; positivity [le_trans (Nat.cast_nonneg _) hx]
    by_cases hi : i + q ≤ j
    · obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' (Nat.le_of_add_left_le hi)
      rw [← sum_Ioc_consecutive _ (show i ≤ m by omega) (by omega), zero, add_zero]
      exact ih _ (by omega) (le_trans (by gcongr; omega) hx)
    have hh := h (i+q) (j-i) (by omega) (by omega) (by omega)
    rw [show i+q+(j-i) = j+q by omega, ← image_add_right_Ioc,
      sum_image (add_left_injective q).injOn] at hh
    simp at hh
    grw [hh, le_abs_self C, hx]

/-- Invert the coprimality condition over divisors of the modulus. -/
lemma sum_eq_sum_divisors {q : ℕ} (hq : q ≠ 0) (χ : DirichletCharacter ℂ q)
    (s : Finset ℕ) :
    ∑ n ∈ s, χ n =
      ∑ d ∈ q.divisors with Squarefree d, μ d * ∑ n ∈ s.filter (d ∣ ·), χ.primitiveCharacter n := by
  rw [sum_filter_of_ne (by simp +contextual [ArithmeticFunction.moebius_ne_zero_iff_squarefree])]
  simp_rw [sum_filter, mul_sum, mul_ite_zero]
  rw [sum_comm (s := q.divisors)]
  refine sum_congr rfl fun n _ => ?_
  have e : q.divisors.filter (· ∣ n) = (n.gcd q).divisors := by
    ext; grind [Nat.gcd_eq_zero_iff, Nat.dvd_gcd_iff]
  rw [← sum_filter, e, ← sum_mul, ← Int.cast_sum, ← ArithmeticFunction.coe_mul_zeta_apply,
    ArithmeticFunction.moebius_mul_coe_zeta, ArithmeticFunction.one_apply]
  split_ifs with hn
  · simpa using (χ.primitiveCharacter_apply_of_isCoprime (Nat.isCoprime_iff_coprime.mpr hn)).symm
  · simpa using χ.map_nonunit (show ¬IsUnit (n : ZMod q) by rwa [ZMod.isUnit_iff_coprime])

/-- **Burgess's bound for all non-principal characters** (`BurgessBound`, with `N ≥ 0`) follows
from the printed primitive statement [HB, Lemma 2.1, k = 3] (`BurgessPrimitive`). -/
public theorem burgessBound_of_primitive (hB : BurgessPrimitive) : BurgessBound := by
  intro ε hε
  obtain ⟨C, hC⟩ := hB _ (half_pos hε)
  obtain ⟨K, hK⟩ := eventually_atTop.1
    (((tendsto_rpow_atTop (half_pos hε)).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 2)
  refine ⟨2^K * |C|, fun q χ hχ N H hH hHq => ?_⟩
  have hq : 0 < q := hH.trans hHq
  have : NeZero q := ⟨hq.ne'⟩
  have : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  have hψ : χ.primitiveCharacter ≠ 1 := by
    intro h; apply hχ; rw [← χ.changeLevel_primitiveCharacter, h, map_one]
  let B := |C| * q ^ᵣ (1/9 + ε/2) * H ^ᵣ (2/3)
  rw [sum_eq_sum_divisors hq.ne']
  grw [norm_sum_le, sum_le_card_nsmul _ _ B ?_]
  · rw [nsmul_eq_mul]
    refine le_trans (b := 2^K * q ^ᵣ (ε/2) * B) ?_ ?_
    · unfold B; gcongr ?_ * _
      -- The large prime factors pay for their own factors of two.
      rw [card, Nat.divisors_filter_squarefree hq.ne', Nat.factors_eq, Multiset.card_map, ← card,
        card_powerset]
      push_cast
      grw [card_le_card_sdiff_add_card (t := range K)] <;> norm_num
      rw [pow_add, mul_comm]
      gcongr
      rw [← prod_const]
      refine le_trans (b := ∏ p ∈ q.primeFactors \ range K, p ^ᵣ (ε/2)) ?_ ?_
      · gcongr; grind
      rw [finsetProd_rpow _ _ (by intros; positivity), ← Nat.cast_prod]
      gcongr
      exact Nat.le_of_dvd hq ((prod_dvd_prod_of_subset _ _ _ sdiff_subset).trans
        (Nat.prod_primeFactors_dvd q))
    unfold B
    rw [show 1/9 + ε = ε/2 + (1/9 + ε/2) by ring, rpow_add (by positivity : (0:ℝ) < q) (ε/2)]
    ring_nf; rfl
  · intro d hd
    obtain ⟨hd,hf⟩ := mem_filter.mp hd
    have hd := Nat.pos_of_mem_divisors hd
    rw [norm_mul, Complex.norm_intCast, ← Int.cast_abs,
      ArithmeticFunction.abs_moebius_eq_one_of_squarefree hf, Int.cast_one, one_mul]
    refine (burgess_multiples hψ (hC _ (NeZero.pos χ.conductor) _ χ.primitiveCharacter_isPrimitive)
      (by positivity) hd (x := H) ?_).trans ?_
    · norm_cast
      rw [Nat.sub_le_iff_le_add, add_comm H, ← Nat.add_mul_div_right N H hd]
      gcongr; nlinarith
    · unfold B; gcongr; exact Nat.le_of_dvd hq χ.conductor_dvd_level

end GradedNear
