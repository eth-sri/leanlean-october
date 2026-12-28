module

public import Erdos408.Extraction.Sieve.Composite
public import Erdos408.Extraction.Sieve.Inert
public import Erdos408.Extraction.Sieve.Smooth

/-!
# The independent divisor model in progressions (Kubilius)

The core of the progression lemma E1. Fix a finite set `𝔅` of primes `p ≤ m`,
a nonnegative weight `f` on `[1, N]`, and coprime moduli `r, ℓ` with `ℓ`
coprime to `𝔅`. For `S ⊆ 𝔅` let `N(S)` be the weight of the `u` with
`r ∣ u + 1`, `ℓ ∣ u` whose set of prime divisors in `𝔅` is exactly `S`, and
let `X = (r ℓ)⁻¹ ∑ f`. Then `∑_S |N(S) - X π_𝔅(S)|` is small:

* sets `S` meeting the primes `p ∣ r` have `N(S) = 0`, and model mass
  `≤ ∑_{p ∣ r} 1/p`;
* for `S` with `∏ S ≤ Y₀`, `BlockSieve` at depth `h` with the sieving primes
  `𝔅 \ (S ∪ {p ∣ r})` gives `N(S) = X π(S) (1 + O(e^{-h}))` up to the
  remainders, which are smooth progression sums (`abs_sum_dvd_sub_le`);
* sets with `∏ S > Y₀` have small model mass `τ`, and the `u` with band part
  above `Y₀` are divisible by some `∏ S'` with `Y₀ < ∏ S' ≤ Y₀ m`.

Consequently, for every function `Ĥ` of the band set with `|Ĥ| ≤ 1`, the
weighted progression sum `∑ f(u) Ĥ(bandSet u)` is `X M_𝔅(Ĥ)` up to the same
error (`exists_abs_sum_bandSet_sub_le`).
-/

@[expose] public section

namespace Erdos408

open Filter Real Finset

namespace Sieve

noncomputable section

/-- The primes of `𝔅` dividing `u`. -/
def bandSet (𝔅 : Finset ℕ) (u)  :=
  𝔅.filter (· ∣ u)

/-! ### Counting with large band parts -/

/-- Greedy: a set of numbers in `[1, m]` with product above `Y ≥ 1` has a subset with
product in `(Y, Y m]`. -/
lemma exists_subset_prod_mem {m Y : ℝ} (hY : 1 ≤ Y) :
    ∀ S : Finset ℕ, (∀ p ∈ S, p ≤ m) → Y < ∏ p ∈ S, (p : ℝ) →
      ∃ S' ⊆ S, Y < ∏ p ∈ S', (p : ℝ) ∧ ∏ p ∈ S', (p : ℝ) ≤ Y * m := by
  intro S
  induction S using Finset.induction_on with
  | empty => grind
  | insert a S ha ih =>
    intro hS h
    by_cases hS₀ : Y < ∏ p ∈ S, (p : ℝ)
    · grind
    · refine ⟨insert a S, le_rfl, h, ?_⟩
      rw [prod_insert ha, mul_comm]
      have ha' : (a : ℝ) ≤ m := by grind
      nlinarith

/-- There are at most `N / (r d) + 1` numbers `u ≤ N` with `r ∣ u + 1` and `d ∣ u`. -/
lemma card_filter_dvd_le {r d } (hr : 0 < r) (hd : 0 < d) (N) :
    #((Icc 1 N).filter fun u => r ∣ u + 1 ∧ d ∣ u) ≤ N / ((r * d : ℕ) : ℝ) + 1 := by
  by_cases hrd : Nat.Coprime r d
  · obtain ⟨v, hv⟩ := exists_modEq_iff hr hrd
    rw [filter_congr fun u _ => hv u]
    have h := abs_card_modEq_sub_le (Nat.mul_pos hr hd) v (le_refl 1) (by omega : 1 ≤ N + 1)
    grind
  · have : (Icc 1 N).filter (fun u => r ∣ u + 1 ∧ d ∣ u) = ∅ := by
      rw [filter_eq_empty_iff]
      rintro u - ⟨h1, h2⟩
      apply hrd
      rw [Nat.Coprime, ← Nat.dvd_one, show 1 = u + 1 - u by omega]
      exact Nat.dvd_sub ((Nat.gcd_dvd_left r d).trans h1) ((Nat.gcd_dvd_right r d).trans h2)
    rw [this, card_empty, Nat.cast_zero]
    positivity

/-- A prime of `𝔅` dividing `u` does not divide `r` when `r ∣ u + 1`. -/
lemma not_dvd_of_dvd_succ {p r u } (hp : p.Prime) (hr : r ∣ u + 1) (hpu : p ∣ u) : ¬ p ∣ r :=
  fun h => hp.one_lt.ne' (Nat.dvd_one.1 (by
    have := (Nat.dvd_sub (h.trans hr) hpu)
    rwa [show u + 1 - u = 1 by omega] at this))

/-! ### The fibers over band sets -/

/-- The `u ≤ N` with `r ∣ u + 1` and `ℓ ∣ u`. -/
def progSet (N r ℓ)  :=
  (Icc 1 N).filter fun u => r ∣ u + 1 ∧ ℓ ∣ u

/-- The weight `N(S)` of the progression with band set exactly `S`. -/
def fiberSum (𝔅) (N r ℓ) (f : ℕ → ℝ) (S)  :=
  ∑ u ∈ (progSet N r ℓ).filter (fun u => bandSet 𝔅 u = S), f u

/-- The model size `X = (r ℓ)⁻¹ ∑ f` of the progression. -/
def progMain (N r ℓ) (f : ℕ → ℝ)  :=
  1 / (r * ℓ : ℕ) * ∑ u ∈ Icc 1 N, f u

section
variable (𝔅 : Finset ℕ)

/-- The band primes not dividing `r`. -/
def bandCoprime (r)  :=
  𝔅 \ 𝔅.filter (· ∣ r)

/-- The weighted progression sum is the sum of the fibers. -/
lemma sum_progSet_eq_sum_fiberSum (N r ℓ) (f)
    (Ĥ : Finset ℕ → ℝ) :
    ∑ u ∈ progSet N r ℓ, f u * Ĥ (bandSet 𝔅 u) =
      ∑ S ∈ 𝔅.powerset, fiberSum 𝔅 N r ℓ f S * Ĥ S := by
  rw [← sum_fiberwise_of_maps_to (g := bandSet 𝔅) (t := 𝔅.powerset)
    (fun u _ => mem_powerset.2 (filter_subset _ _))]
  refine sum_congr rfl fun S _ => ?_
  rw [fiberSum, sum_mul]
  exact sum_congr rfl fun u hu => by grind

end

/-! ### The sieve on one fiber -/

/-- `BlockSieve` for the divisibility conditions `p ∣ u` with `g(p) = 1/p`, at fixed
constants `h₀` and `K`. -/
def DvdSieve (h₀ : ℕ) (KB)  :=
  ∀ (objs : Finset ℕ) (wt : ℕ → ℝ) (P : Finset ℕ) (z X : ℝ), (∀ u ∈ objs, 0 ≤ wt u) → 1 ≤ z →
    (∀ p ∈ P, p.Prime ∧ p ≤ z) → 0 ≤ X → ∀ h : ℕ, Even h → h₀ ≤ h →
    |∑ u ∈ objs.filter (fun u => ∀ p ∈ P, ¬ p ∣ u), wt u - X * ∏ p ∈ P, (1 - 1 / (p : ℝ))| ≤
      KB * exp (- h) * (X * ∏ p ∈ P, (1 - 1 / (p : ℝ))) +
        KB * ∑ D ∈ P.powerset.filter (fun D => (∏ p ∈ D, p : ℕ) ≤ z ^ (4 * h + 2)),
          |∑ u ∈ objs.filter (fun u => ∀ p ∈ D, p ∣ u), wt u - X * ∏ p ∈ D, 1 / (p : ℝ)|

/-- A product of primes not dividing `n` is coprime to `n`. -/
lemma coprime_prod_of_not_dvd {S } (hS : ∀ p ∈ S, p.Prime) {n }
    (hn : ∀ p ∈ S, ¬ p ∣ n) : Nat.Coprime n (∏ p ∈ S, p) :=
  Nat.Coprime.prod_right fun p hp => ((hS p hp).coprime_iff_not_dvd.2 (hn p hp)).symm

/-- Products over disjoint sets of primes are coprime. -/
lemma coprime_prod_prod {S D } (hS : ∀ p ∈ S, p.Prime) (hD : ∀ p ∈ D, p.Prime)
    (hSD : Disjoint S D) : Nat.Coprime (∏ p ∈ S, p) (∏ p ∈ D, p) :=
  Nat.Coprime.prod_left fun p hp => coprime_prod_of_not_dvd hD fun q hq hqp =>
    disjoint_left.1 hSD hp (by rwa [(Nat.prime_dvd_prime_iff_eq (hD q hq) (hS p hp)).1 hqp] at hq)

/-! ### The total variation of the band sets -/

/-- The independent divisor model in a progression: for `|Ĥ| ≤ 1`,
`|∑_{u ≤ N, r ∣ u+1, ℓ ∣ u} f(u) Ĥ(bandSet u) - X M_𝔅(Ĥ)|` is at most
`X (|K| e^{-h} + 2 ∑_{p ∣ r} 1/p + τ) + Y₀ |K| m^{4h+2} V + M₀ (N τ / (r ℓ) + Y₀ m)`. -/
lemma abs_sum_bandSet_sub_le {h₀ : ℕ} {KB } (hBS : DvdSieve h₀ KB) {𝔅 : Finset ℕ} {m }
    (h𝔅 : ∀ p ∈ 𝔅, p.Prime ∧ (p : ℝ) ≤ m) (hm : 1 ≤ m) {N r ℓ } (hr : 0 < r) (hℓ : 0 < ℓ)
    (hrℓ : Nat.Coprime r ℓ) (hℓ𝔅 : ∀ p ∈ 𝔅, ¬ p ∣ ℓ) {f } (hf0 : f 0 = 0)
    (hf : ∀ u, 0 ≤ f u) {M₀ } (hfM : ∀ u, f u ≤ M₀) {V }
    (hV : ∑ k ∈ Icc 1 N, |f k - f (k - 1)| ≤ V) {h : ℕ} (heven : Even h) (hh : h₀ ≤ h)
    {Y₀ : ℝ} (hY₀ : 1 ≤ Y₀) (Ĥ) (hĤ : ∀ S, |Ĥ S| ≤ 1) :
    |∑ u ∈ progSet N r ℓ, f u * Ĥ (bandSet 𝔅 u) - progMain N r ℓ f * modelMean 𝔅 Ĥ| ≤
      progMain N r ℓ f * (|KB| * exp (- h) + 2 * ∑ p ∈ 𝔅.filter (· ∣ r), (1 : ℝ) / p +
          ∑ S ∈ 𝔅.powerset.filter (fun S : Finset ℕ => Y₀ < ∏ p ∈ S, (p : ℝ)),
            1 / ∏ p ∈ S, (p : ℝ)) +
        Y₀ * (|KB| * (m ^ (4 * h + 2) * V)) +
        M₀ * (N / (r * ℓ : ℕ) *
          ∑ S ∈ 𝔅.powerset.filter (fun S : Finset ℕ => Y₀ < ∏ p ∈ S, (p : ℝ)),
            1 / ∏ p ∈ S, (p : ℝ) + Y₀ * m) := by
  set X := progMain N r ℓ f
  set 𝔅' := bandCoprime 𝔅 r
  set g : Finset ℕ → ℝ := fun S => |fiberSum 𝔅 N r ℓ f S - X * modelWeight 𝔅 S|
  have h𝔅p : ∀ p ∈ 𝔅, p.Prime := by grind
  have h𝔅0 : ∀ p ∈ 𝔅, 0 < p := fun p hp => (h𝔅p p hp).pos
  have hX0 : 0 ≤ X := by
    simp only [X, progMain]
    exact mul_nonneg (by positivity) (sum_nonneg fun u _ => hf u)
  -- reduce to the total variation `∑_S |N(S) - X π(S)|`
  have h1 : |∑ u ∈ progSet N r ℓ, f u * Ĥ (bandSet 𝔅 u) - X * modelMean 𝔅 Ĥ| ≤
      ∑ S ∈ 𝔅.powerset, g S := by
    rw [sum_progSet_eq_sum_fiberSum, modelMean, mul_sum, ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun S _ => ?_)
    rw [show fiberSum 𝔅 N r ℓ f S * Ĥ S - X * (modelWeight 𝔅 S * Ĥ S) =
      (fiberSum 𝔅 N r ℓ f S - X * modelWeight 𝔅 S) * Ĥ S by ring, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (hĤ S)
  -- split the band sets into three classes
  have hsplit : ∑ S ∈ 𝔅.powerset, g S =
      ∑ S ∈ 𝔅.powerset.filter (fun S => ¬ S ⊆ 𝔅'), g S +
        ∑ S ∈ 𝔅.powerset.filter (fun S => S ⊆ 𝔅' ∧ ∏ p ∈ S, (p : ℝ) ≤ Y₀), g S +
        ∑ S ∈ 𝔅.powerset.filter (fun S => S ⊆ 𝔅' ∧ Y₀ < ∏ p ∈ S, (p : ℝ)), g S := by
    rw [← sum_filter_add_sum_filter_not 𝔅.powerset (fun S => S ⊆ 𝔅'),
      ← sum_filter_add_sum_filter_not (𝔅.powerset.filter (fun S => S ⊆ 𝔅'))
        (fun S => ∏ p ∈ S, (p : ℝ) ≤ Y₀), filter_filter, filter_filter]
    simp only [not_le]
    ring
  -- the sets meeting the primes `p ∣ r`
  have hQ₁ : ∑ S ∈ 𝔅.powerset.filter (fun S => ¬ S ⊆ 𝔅'), g S ≤
      X * ∑ p ∈ 𝔅.filter (· ∣ r), (1 : ℝ) / p := by
    calc ∑ S ∈ 𝔅.powerset.filter (fun S => ¬ S ⊆ 𝔅'), g S
        = ∑ S ∈ 𝔅.powerset.filter (fun S => ¬ S ⊆ 𝔅'), X * modelWeight 𝔅 S := by
          refine sum_congr rfl fun S hS => ?_
          obtain ⟨hS𝔅, hS'⟩ := mem_filter.1 hS
          simp only [g]
          rw [show fiberSum 𝔅 N r ℓ f S = 0 by
              refine sum_eq_zero fun u hu => ?_
              exfalso
              obtain ⟨hu, hband⟩ := mem_filter.1 hu
              obtain ⟨-, hru, -⟩ := mem_filter.1 hu
              obtain ⟨p, hpS, hp⟩ := not_subset.1 hS'
              have hp𝔅 := (mem_powerset.1 hS𝔅) hpS
              exact not_dvd_of_dvd_succ (h𝔅p p hp𝔅) hru (show p ∣ u by
                  rw [← hband] at hpS
                  exact (mem_filter.1 hpS).2) (by
                      by_contra h
                      exact hp (mem_sdiff.2 ⟨hp𝔅, fun h' => h (mem_filter.1 h').2⟩)), zero_sub, abs_neg,
            abs_of_nonneg (mul_nonneg hX0 (modelWeight_nonneg h𝔅0 S))]
      _ ≤ _ := by
          rw [← mul_sum]
          exact mul_le_mul_of_nonneg_left (by
              set R := 𝔅.filter (· ∣ r)
              refine (sum_le_sum (show ∀ S ∈ 𝔅.powerset.filter (fun S => ¬ S ⊆ bandCoprime 𝔅 r), modelWeight 𝔅 S ≤ ∑ p ∈ R, if p ∈ S then modelWeight 𝔅 S else 0 by
                  intro S hS
                  obtain ⟨hS𝔅, hS'⟩ := mem_filter.1 hS
                  obtain ⟨p, hpS, hp⟩ := not_subset.1 hS'
                  have hpR : p ∈ R := by
                    by_contra h
                    exact hp (Finset.mem_sdiff.2 ⟨mem_powerset.1 hS𝔅 hpS, h⟩)
                  rw [← sum_filter]
                  exact single_le_sum (f := fun _ => modelWeight 𝔅 S) (fun _ _ => modelWeight_nonneg h𝔅0 S)
                    (mem_filter.2 ⟨hpR, hpS⟩))).trans ?_
              rw [sum_comm]
              refine sum_le_sum fun p hp => ?_
              rw [← show ∑ S ∈ 𝔅.powerset with p ∈ S, modelWeight 𝔅 S = 1 / p by
                  have h : ∑ S ∈ 𝔅.powerset with p ∈ S, modelWeight 𝔅 S =
                      modelMean 𝔅 fun S => if p ∈ S then 1 else 0 := by
                    rw [modelMean, sum_filter]
                    simp
                  rw [h, ← insert_erase ((mem_filter.1 hp).1), modelMean_insert (notMem_erase p 𝔅), show modelMean (𝔅.erase p) (fun S => if p ∈ S then 1 else 0) = 0 by
                      rw [modelMean_congr  fun S hS =>
                        ite_eq_right fun h => notMem_erase p 𝔅 (hS h)]
                      exact modelMean_const _ 0, modelMean_congr  fun T _ => ite_eq_left (mem_insert_self p T),
                    modelMean_const]
                  ring, ← sum_filter]
              exact sum_le_sum_of_subset_of_nonneg (fun S hS => by
                grind) fun S _ _ => modelWeight_nonneg h𝔅0 S) hX0
  have hQ₂ := show ∑ S ∈ 𝔅.powerset.filter (fun S => S ⊆ bandCoprime 𝔅 r ∧ ∏ p ∈ S, (p : ℝ) ≤ Y₀), |fiberSum 𝔅 N r ℓ f S - progMain N r ℓ f * modelWeight 𝔅 S| ≤ progMain N r ℓ f * (|KB| * exp (-(h : ℝ)) + ∑ p ∈ 𝔅.filter (· ∣ r), (1 : ℝ) / p) + Y₀ * (|KB| * (m ^ (4 * h + 2) * V)) by
      set 𝔅' := bandCoprime 𝔅 r
      set Q := 𝔅.powerset.filter (fun S => S ⊆ 𝔅' ∧ ∏ p ∈ S, (p : ℝ) ≤ Y₀)
      set X := progMain N r ℓ f
      set σ := ∑ p ∈ 𝔅.filter (· ∣ r), (1 : ℝ) / p
      have h𝔅p : ∀ p ∈ 𝔅, p.Prime := by grind
      have h𝔅'0 : ∀ p ∈ 𝔅', 0 < p := fun p hp => (h𝔅p p (Finset.mem_sdiff.1 hp).1).pos
      have hX0 : 0 ≤ X := mul_nonneg (by positivity) (sum_nonneg fun u _ => hf u)
      have hV0 : 0 ≤ V := (sum_nonneg fun _ _ => abs_nonneg _).trans hV
      calc _ ≤ _ := sum_le_sum (show ∀ S ∈ Q, |fiberSum 𝔅 N r ℓ f S - X * modelWeight 𝔅 S| ≤ (|KB| * exp (-(h : ℝ)) + σ) * (X * modelWeight 𝔅' S) + |KB| * (m ^ (4 * h + 2) * V) by
                intro S hS
                have h1 := show |fiberSum 𝔅 N r ℓ f S - progMain N r ℓ f * modelWeight (bandCoprime 𝔅 r) S| ≤ |KB| * exp (-(h : ℝ)) * (progMain N r ℓ f * modelWeight (bandCoprime 𝔅 r) S) + |KB| * (m ^ (4 * h + 2) * V) by
                    set 𝔅' := bandCoprime 𝔅 r
                    have h𝔅' : ∀ p ∈ 𝔅', p ∈ 𝔅 ∧ ¬ p ∣ r := fun p hp => by
                      obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 hp
                      exact ⟨h1, fun h => h2 (mem_filter.2 ⟨h1, h⟩)⟩
                    have h𝔅p : ∀ p ∈ 𝔅, p.Prime := by grind
                    have hSp : ∀ p ∈ S, p.Prime := by grind
                    set P := 𝔅' \ S
                    have hPp : ∀ p ∈ P, p.Prime := by grind
                    set d := ℓ * ∏ p ∈ S, p
                    have hd : 0 < d := Nat.mul_pos hℓ (prod_pos fun p hp => (hSp p hp).pos)
                    set objs := (Icc 1 N).filter fun u => r ∣ u + 1 ∧ d ∣ u
                    set X' := progMain N r ℓ f * ∏ p ∈ S, (1 : ℝ) / p
                    have hX0 : 0 ≤ progMain N r ℓ f := by
                      rw [progMain]
                      exact mul_nonneg (by positivity) (sum_nonneg fun u _ => hf u)
                    have hX'0 : 0 ≤ X' := by positivity
                    have hsieve := hBS objs f P m X' (fun u _ => hf u) hm (fun p hp =>
                      ⟨hPp p hp, (h𝔅 p (h𝔅' p (Finset.mem_sdiff.1 hp).1).1).2⟩) hX'0 h heven hh
                    rw [show objs.filter (fun u => ∀ p ∈ P, ¬ p ∣ u) = (progSet N r ℓ).filter (fun u => bandSet 𝔅 u = S) by
                        ext u
                        simp only [objs, progSet, mem_filter]
                        constructor
                        · rintro ⟨⟨hu, hru, hdu⟩, hP⟩
                          refine ⟨⟨hu, hru, (Dvd.intro _ rfl).trans hdu⟩, ?_⟩
                          ext p
                          simp only [bandSet, mem_filter]
                          constructor
                          · rintro ⟨hp𝔅, hpu⟩
                            by_contra hpS
                            by_cases hpr : p ∣ r
                            · exact not_dvd_of_dvd_succ (h𝔅p p hp𝔅) hru hpu hpr
                            · exact hP p (Finset.mem_sdiff.2 ⟨Finset.mem_sdiff.2 ⟨hp𝔅, fun h => hpr (mem_filter.1 h).2⟩, hpS⟩) hpu
                          · intro hpS
                            exact ⟨(h𝔅' p (((mem_filter.1 hS).2.1) hpS)).1, (dvd_prod_of_mem _ hpS).trans ((Dvd.intro_left _ rfl).trans hdu)⟩
                        · rintro ⟨⟨hu, hru, hℓu⟩, hband⟩
                          refine ⟨⟨hu, hru, (show Nat.Coprime ℓ (∏ p ∈ S, p) by grind [coprime_prod_of_not_dvd]).mul_dvd_of_dvd_of_dvd hℓu (prod_primes_dvd u (fun p hp => (hSp p hp).prime)
                                fun p hp => by rw [← hband] at hp; exact (mem_filter.1 hp).2)⟩, fun p hp hpu => ?_⟩
                          obtain ⟨hp𝔅', hpS⟩ := Finset.mem_sdiff.1 hp
                          exact hpS (by rw [← hband]; exact mem_filter.2 ⟨(h𝔅' p hp𝔅').1, hpu⟩), show X' * ∏ p ∈ P, (1 - 1 / (p : ℝ)) = progMain N r ℓ f * modelWeight 𝔅' S by
                        rw [modelWeight]
                        ring] at hsieve
                    have h1 : KB * exp (-h) * (progMain N r ℓ f * modelWeight 𝔅' S) ≤
                        |KB| * exp (-h) * (progMain N r ℓ f * modelWeight 𝔅' S) :=
                      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) (exp_pos _).le) (mul_nonneg hX0 (modelWeight_nonneg (fun p hp => (h𝔅p p (h𝔅' p hp).1).pos) S))
                    have h2 := mul_le_mul_of_nonneg_right (le_abs_self KB) (show 0 ≤ ∑ D ∈ P.powerset.filter (fun D => (∏ p ∈ D, p : ℕ) ≤ m ^ (4 * h + 2)), |∑ u ∈ objs.filter (fun u => ∀ p ∈ D, p ∣ u), f u - X' * ∏ p ∈ D, 1 / (p : ℝ)| by positivity)
                    have h3 := mul_le_mul_of_nonneg_left (show ∑ D ∈ P.powerset.filter (fun D => (∏ p ∈ D, p : ℕ) ≤ m ^ (4 * h + 2)), |∑ u ∈ objs.filter (fun u => ∀ p ∈ D, p ∣ u), f u - X' * ∏ p ∈ D, 1 / (p : ℝ)| ≤ m ^ (4 * h + 2) * V by
                        calc _ ≤ _ :=
                              sum_le_sum fun D hD => (show ∀ D ∈ P.powerset, |∑ u ∈ objs.filter (fun u => ∀ p ∈ D, p ∣ u), f u - X' * ∏ p ∈ D, 1 / (p : ℝ)| ≤ V by
                                  intro D hD
                                  have hDP := mem_powerset.1 hD
                                  have hDp : ∀ p ∈ D, p.Prime := by grind
                                  have hrd : Nat.Coprime r (d * ∏ p ∈ D, p) := by
                                    refine Nat.Coprime.mul_right (Nat.Coprime.mul_right hrℓ ?_) ?_
                                    · grind [coprime_prod_of_not_dvd]
                                    grind [coprime_prod_of_not_dvd]
                                  rw [show objs.filter (fun u => ∀ p ∈ D, p ∣ u) = (Icc 1 N).filter (fun u => r ∣ u + 1 ∧ d * ∏ p ∈ D, p ∣ u) by
                                      ext u
                                      simp only [objs, mem_filter]
                                      constructor
                                      · rintro ⟨⟨hu, hru, hdu⟩, hD'⟩
                                        exact ⟨hu, hru, (show Nat.Coprime d (∏ p ∈ D, p) by
                                            refine Nat.coprime_mul_iff_left.2 ⟨coprime_prod_of_not_dvd hDp fun p hp =>
                                              hℓ𝔅 p (h𝔅' p (Finset.mem_sdiff.1 (hDP hp)).1).1, coprime_prod_prod hSp hDp ?_⟩
                                            exact disjoint_left.2 fun p hpS hpD => (Finset.mem_sdiff.1 (hDP hpD)).2 hpS).mul_dvd_of_dvd_of_dvd hdu
                                          (prod_primes_dvd u (fun p hp => (hDp p hp).prime) hD')⟩
                                      · rintro ⟨hu, hru, h⟩
                                        exact ⟨⟨hu, hru, (Dvd.intro _ rfl).trans h⟩, fun p hp =>
                                          (dvd_prod_of_mem _ hp).trans ((Dvd.intro_left _ rfl).trans h)⟩, show X' * ∏ p ∈ D, 1 / (p : ℝ) = 1 / (r * (d * ∏ p ∈ D, p) : ℕ) * ∑ u ∈ Icc 1 N, f u by
                                      simp only [X', progMain, d]
                                      push_cast
                                      rw [prod_div_distrib, prod_div_distrib, prod_const_one, prod_const_one]
                                      field_simp]
                                  exact (show |∑ u ∈ (Icc 1 N).filter (fun u => r ∣ u + 1 ∧ d * ∏ i ∈ D, i ∣ u), f u - 1 / ((r * (d * ∏ i ∈ D, i) : ℕ) : ℝ) * ∑ u ∈ Icc 1 N, f u| ≤ ∑ m ∈ Icc 1 N, |f m - f (m - 1)| by
                                      obtain ⟨v, hv⟩ := exists_modEq_iff hr hrd
                                      rw [filter_congr fun u _ => hv u]
                                      exact abs_sum_modEq_sub_le (Nat.mul_pos hr (Nat.mul_pos hd (prod_pos fun p hp => (hDp p hp).pos))) v N hf0).trans hV) D (mem_filter.1 hD).1
                          _ = #(P.powerset.filter (fun D => ((∏ p ∈ D, p : ℕ) : ℝ) ≤ m ^ (4 * h + 2))) * V := by
                              simp
                          _ ≤ _ :=
                              mul_le_mul_of_nonneg_right (card_powerset_prod_le hPp (by positivity)) ((sum_nonneg fun _ _ => abs_nonneg _).trans hV)) (abs_nonneg KB)
                    calc _ ≤ _ := hsieve
                      _ ≤ _ := by linarith
                have h2 := (show ∀ S ∈ Q, |X * modelWeight 𝔅' S - X * modelWeight 𝔅 S| ≤ X * modelWeight 𝔅' S * σ by
                    intro S hS
                    rw [show modelWeight 𝔅 S = modelWeight 𝔅' S * ∏ p ∈ 𝔅.filter (· ∣ r), (1 - (1 : ℝ) / p) from modelWeight_sdiff (filter_subset _ _) ((mem_filter.1 hS).2.1)]
                    have h0 : 0 ≤ modelWeight 𝔅' S := modelWeight_nonneg h𝔅'0 S
                    have hprod := prod_mem_unit (𝔅.filter (· ∣ r)) (fun p => 1 - (1 : ℝ) / p) fun p hp => by
                      have : (1 : ℝ) ≤ p := by exact_mod_cast (h𝔅p p (mem_filter.1 hp).1).one_lt.le
                      constructor
                      · rw [sub_nonneg, div_le_one (by linarith)]
                        exact this
                      simp
                    have h1 := one_sub_prod_one_sub_le (𝔅.filter (· ∣ r)) (fun p => (1 : ℝ) / p) fun p hp => by
                      have : (1 : ℝ) ≤ p := by exact_mod_cast (h𝔅p p (mem_filter.1 hp).1).one_lt.le
                      exact ⟨by positivity, by rw [div_le_one (by linarith)]; exact this⟩
                    rw [show X * modelWeight 𝔅' S - X * (modelWeight 𝔅' S * ∏ p ∈ 𝔅.filter (· ∣ r),
                        (1 - (1 : ℝ) / p)) = X * modelWeight 𝔅' S * (1 - ∏ p ∈ 𝔅.filter (· ∣ r),
                        (1 - (1 : ℝ) / p)) by ring, abs_mul, abs_of_nonneg (mul_nonneg hX0 h0),
                      abs_of_nonneg (by linarith)]
                    gcongr) S hS
                have h3 := abs_sub_le (fiberSum 𝔅 N r ℓ f S) (X * modelWeight 𝔅' S) (X * modelWeight 𝔅 S)
                nlinarith)
        _ = (|KB| * exp (-(h : ℝ)) + σ) * ∑ S ∈ Q, X * modelWeight 𝔅' S +
            #Q * (|KB| * (m ^ (4 * h + 2) * V)) := by
            rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
        _ ≤ _ :=
            add_le_add (mul_le_mul_of_nonneg_left (show ∑ S ∈ Q, X * modelWeight 𝔅' S ≤ X by
                rw [← mul_sum]
                refine mul_le_of_le_one_right hX0 ?_
                rw [← sum_modelWeight 𝔅']
                exact sum_le_sum_of_subset_of_nonneg (fun S hS => mem_powerset.2 (mem_filter.1 hS).2.1)
                  fun S _ _ => modelWeight_nonneg h𝔅'0 S) (by positivity))
              (mul_le_mul_of_nonneg_right (show #Q ≤ Y₀ by
                  refine le_trans ?_ (card_powerset_prod_le h𝔅p (by linarith))
                  refine Nat.cast_le.2 (card_le_card fun S hS => ?_)
                  obtain ⟨hS𝔅, -, hSY⟩ := mem_filter.1 hS
                  refine mem_filter.2 ⟨hS𝔅, ?_⟩
                  push_cast
                  exact hSY) (by positivity))
        _ = _ := by ring
  have hQ₃ := show ∑ S ∈ 𝔅.powerset.filter (fun S => S ⊆ bandCoprime 𝔅 r ∧ Y₀ < ∏ p ∈ S, (p : ℝ)), |fiberSum 𝔅 N r ℓ f S - progMain N r ℓ f * modelWeight 𝔅 S| ≤ M₀ * (N / ((r * ℓ : ℕ) : ℝ) * ∑ S ∈ 𝔅.powerset.filter (fun S : Finset ℕ => Y₀ < ∏ p ∈ S, (p : ℝ)), 1 / ∏ p ∈ S, (p : ℝ) + Y₀ * m) + progMain N r ℓ f * ∑ S ∈ 𝔅.powerset.filter (fun S : Finset ℕ => Y₀ < ∏ p ∈ S, (p : ℝ)), 1 / ∏ p ∈ S, (p : ℝ) by
      set Q := 𝔅.powerset.filter (fun S => S ⊆ bandCoprime 𝔅 r ∧ Y₀ < ∏ p ∈ S, (p : ℝ))
      set X := progMain N r ℓ f
      have h𝔅0 : ∀ p ∈ 𝔅, 0 < p := fun p hp => (h𝔅 p hp).1.pos
      have hX0 : 0 ≤ X := by
        simp only [X, progMain]
        exact mul_nonneg (by positivity) (sum_nonneg fun u _ => hf u)
      have hM0 : 0 ≤ M₀ := (hf 0).trans (hfM 0)
      have hN0 : ∀ S, 0 ≤ fiberSum 𝔅 N r ℓ f S := fun S => sum_nonneg fun u _ => hf u
      have hterm : ∀ S ∈ Q, |fiberSum 𝔅 N r ℓ f S - X * modelWeight 𝔅 S| ≤
          fiberSum 𝔅 N r ℓ f S + X * (1 / ∏ p ∈ S, (p : ℝ)) := by
        intro S _
        have h1 := mul_le_mul_of_nonneg_left (show modelWeight 𝔅 S ≤ 1 / ∏ p ∈ S, (p : ℝ) by
            rw [modelWeight, one_div, ← prod_inv_distrib]
            calc _ ≤ _ :=
                  mul_le_mul_of_nonneg_left (prod_le_one₀ (fun p hp => by
                        have : (1 : ℝ) ≤ p := by exact_mod_cast h𝔅0 p (Finset.mem_sdiff.1 hp).1
                        rwa [sub_nonneg, div_le_one (by linarith)]) fun p _ => by
                          simp) (by positivity)
              _ = _ := by simp) hX0
        have h2 := mul_nonneg hX0 (modelWeight_nonneg h𝔅0 S)
        grind
      have hcount := show (#((Icc 1 N).filter fun u => (r ∣ u + 1 ∧ ℓ ∣ u) ∧ Y₀ < ∏ p ∈ bandSet 𝔅 u, (p : ℝ)) : ℝ) ≤ N / ((r * ℓ : ℕ) : ℝ) * ∑ S ∈ 𝔅.powerset.filter (fun S : Finset ℕ => Y₀ < ∏ p ∈ S, (p : ℝ)), 1 / ∏ p ∈ S, (p : ℝ) + Y₀ * m by
          set T := 𝔅.powerset.filter fun S : Finset ℕ => Y₀ < ∏ p ∈ S, (p : ℝ) ∧ ∏ p ∈ S, (p : ℝ) ≤ Y₀ * m
          have h𝔅p : ∀ p ∈ 𝔅, p.Prime := by grind
          have hprod : ∀ S ∈ T, ((∏ p ∈ S, p : ℕ) : ℝ) = ∏ p ∈ S, (p : ℝ) := by simp
          calc _
              ≤ ∑ S ∈ T, (#((Icc 1 N).filter fun u => r ∣ u + 1 ∧ ℓ * ∏ p ∈ S, p ∣ u) : ℝ) := by
                exact_mod_cast (card_le_card (show (Icc 1 N).filter (fun u => (r ∣ u + 1 ∧ ℓ ∣ u) ∧ Y₀ < ∏ p ∈ bandSet 𝔅 u, (p : ℝ)) ⊆ T.biUnion fun S : Finset ℕ => (Icc 1 N).filter fun u => r ∣ u + 1 ∧ ℓ * ∏ p ∈ S, p ∣ u by
                    intro u hu
                    obtain ⟨hu1, ⟨hru, hℓu⟩, hY⟩ := mem_filter.1 hu
                    obtain ⟨S', hS', h1, h2⟩ := exists_subset_prod_mem hY₀ (bandSet 𝔅 u)
                      (fun p hp => (h𝔅 p (mem_filter.1 hp).1).2) hY
                    have hS'𝔅 := hS'.trans (filter_subset _ _)
                    exact mem_biUnion.2 ⟨S', mem_filter.2 ⟨mem_powerset.2 hS'𝔅, h1, h2⟩,
                      mem_filter.2 ⟨hu1, hru, (Nat.Coprime.prod_right fun p hp =>
                            ((h𝔅p p (hS'𝔅 hp)).coprime_iff_not_dvd.2 (hℓ𝔅 p (hS'𝔅 hp))).symm).mul_dvd_of_dvd_of_dvd hℓu (prod_primes_dvd u
                            (fun p hp => (h𝔅p p (hS'𝔅 hp)).prime) fun p hp => (mem_filter.1 (hS' hp)).2)⟩⟩)).trans card_biUnion_le
            _ ≤ _ := sum_le_sum (show ∀ S ∈ T, #((Icc 1 N).filter fun u => r ∣ u + 1 ∧ ℓ * ∏ p ∈ S, p ∣ u) ≤ N / (r * ℓ : ℕ) * (1 / ∏ p ∈ S, (p : ℝ)) + 1 by
                intro S hS
                refine (card_filter_dvd_le hr (Nat.mul_pos hℓ ((fun S hS => prod_pos fun p hp =>
                      (h𝔅p p (mem_powerset.1 (mem_filter.1 hS).1 hp)).pos) S hS)) N).trans (le_of_eq ?_)
                grind)
            _ = _ := by
                rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_one]
            _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (show ∑ S ∈ T, 1 / ∏ p ∈ S, (p : ℝ) ≤ ∑ S ∈ 𝔅.powerset.filter (fun S : Finset ℕ => Y₀ < ∏ p ∈ S, (p : ℝ)), 1 / ∏ p ∈ S, (p : ℝ) by
                refine sum_le_sum_of_subset_of_nonneg (fun S hS => ?_) fun S _ _ => ?_
                · grind
                positivity) (by positivity)) (by
                refine le_trans ?_ (card_powerset_prod_le h𝔅p (by positivity))
                refine Nat.cast_le.2 (card_le_card fun S hS => ?_)
                grind)
      rw [← show (progSet N r ℓ).filter (fun u => Y₀ < ∏ p ∈ bandSet 𝔅 u, (p : ℝ)) = (Icc 1 N).filter fun u => (r ∣ u + 1 ∧ ℓ ∣ u) ∧ Y₀ < ∏ p ∈ bandSet 𝔅 u, (p : ℝ) by rw [progSet, filter_filter]] at hcount
      calc _ ≤ _ := sum_le_sum hterm
        _ = _ := sum_add_distrib
        _ ≤ _ := add_le_add ((show ∑ S ∈ Q, fiberSum 𝔅 N r ℓ f S ≤ ∑ u ∈ (progSet N r ℓ).filter (fun u => Y₀ < ∏ p ∈ bandSet 𝔅 u, (p : ℝ)), f u by
            rw [show ∑ S ∈ Q, fiberSum 𝔅 N r ℓ f S = ∑ u ∈ (progSet N r ℓ).filter (fun u => bandSet 𝔅 u ∈ Q), f u by
                rw [← sum_fiberwise_of_maps_to (g := bandSet 𝔅) (t := Q) fun u hu => (mem_filter.1 hu).2]
                refine sum_congr rfl fun S hS => ?_
                rw [fiberSum, filter_filter]
                congr 1
                grind]
            exact sum_le_sum_of_subset_of_nonneg (fun u hu => by
              grind) fun u _ _ => hf u).trans ((show ∑ u ∈ (progSet N r ℓ).filter (fun u => Y₀ < ∏ p ∈ bandSet 𝔅 u, (p : ℝ)), f u ≤ M₀ * #((progSet N r ℓ).filter (fun u => Y₀ < ∏ p ∈ bandSet 𝔅 u, (p : ℝ))) by
            calc _ ≤ _ :=
                  sum_le_sum fun u _ => hfM u
              _ = _ := by rw [sum_const, nsmul_eq_mul, mul_comm]).trans (mul_le_mul_of_nonneg_left hcount hM0))) (by
            rw [← mul_sum]
            refine mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg (fun S hS => ?_)
              fun S _ _ => by positivity) hX0
            grind)
  grind

/-! ### Summing over the moduli -/

/-! ### Rankin's bound for the model tail -/

/-- The weighted progression sum is a combination of the sums over `progSet`. -/
lemma sum_filter_mul_sum_eq {ι } (S) (ℓ : ι → ℕ) (b : ι → ℝ) (N r)
    (f H : ℕ → ℝ) :
    ∑ u ∈ (Icc 1 N).filter (r ∣ · + 1), f u * (∑ i ∈ S with ℓ i ∣ u, b i) * H u =
      ∑ i ∈ S, b i * ∑ u ∈ progSet N r (ℓ i), f u * H u := by
  calc _
      = ∑ u ∈ (Icc 1 N).filter (r ∣ · + 1), ∑ i ∈ S,
          if ℓ i ∣ u then b i * (f u * H u) else 0 := by
        refine sum_congr rfl fun u _ => ?_
        rw [sum_filter, mul_sum, sum_mul]
        grind
    _ = ∑ i ∈ S, ∑ u ∈ (Icc 1 N).filter (r ∣ · + 1),
          if ℓ i ∣ u then b i * (f u * H u) else 0 := sum_comm
    _ = _ := by
        refine sum_congr rfl fun i _ => ?_
        rw [← sum_filter, filter_filter, ← mul_sum]
        rfl

/-- E1 at a fixed scale: summing the model comparison over the moduli `r ≤ R` and the long
moduli `ℓ_i`. If the relative error is at most `δ` for every `r ≤ R`, the total is at most
`N M₀ H_R Λ δ + R #S (Y₀ |K| m^{4h+2} V + M₀ Y₀ m)`, where `H_R ≥ ∑_{r ≤ R} 1/r` and
`Λ ≥ ∑ 1/ℓ_i`. -/
lemma sum_progression_le {h₀ : ℕ} {KB } (hBS : DvdSieve h₀ KB) {𝔅 : Finset ℕ} {m }
    (h𝔅 : ∀ p ∈ 𝔅, p.Prime ∧ (p : ℝ) ≤ m) (hm : 1 ≤ m) {N R } {ι } (S)
    (ℓ : ι → ℕ) (b : ι → ℝ) (hℓ : ∀ i ∈ S, 0 < ℓ i)
    (hrℓ : ∀ r ∈ Icc 1 R, ∀ i ∈ S, Nat.Coprime r (ℓ i)) (hℓ𝔅 : ∀ i ∈ S, ∀ p ∈ 𝔅, ¬ p ∣ ℓ i)
    (hb : ∀ i ∈ S, |b i| ≤ 1) {f : ℕ → ℝ} (hf0 : f 0 = 0) (hf : ∀ u, 0 ≤ f u) {M₀ }
    (hfM : ∀ u, f u ≤ M₀) {V } (hV : ∑ k ∈ Icc 1 N, |f k - f (k - 1)| ≤ V) {h : ℕ}
    (heven : Even h) (hh : h₀ ≤ h) {Y₀ } (hY₀ : 1 ≤ Y₀) (H : ℕ → ℝ)
    (hH : ∀ n, |H n| ≤ 1) (hHb : ∀ n, H n = H (∏ p ∈ bandSet 𝔅 n, p)) {δ HR Λ : ℝ}
    (hδ : ∀ r ∈ Icc 1 R, |KB| * exp (- h) + 2 * ∑ p ∈ 𝔅.filter (· ∣ r), (1 : ℝ) / p +
      2 * ∑ S ∈ 𝔅.powerset.filter (fun S : Finset ℕ => Y₀ < ∏ p ∈ S, (p : ℝ)),
        1 / ∏ p ∈ S, (p : ℝ) ≤ δ)
    (hδ0 : 0 ≤ δ) (hHR : ∑ r ∈ Icc 1 R, (1 : ℝ) / r ≤ HR) (hΛ : ∑ i ∈ S, (1 : ℝ) / ℓ i ≤ Λ) :
    ∑ r ∈ Icc 1 R, |∑ u ∈ (Icc 1 N).filter (r ∣ · + 1), f u * (∑ i ∈ S with ℓ i ∣ u, b i) * H u -
        ∑ i ∈ S, b i * (progMain N r (ℓ i) f * modelMean 𝔅 fun T => H (∏ p ∈ T, p))| ≤
      N * M₀ * HR * Λ * δ + R * #S * (Y₀ * (|KB| * (m ^ (4 * h + 2) * V)) + M₀ * (Y₀ * m)) := by
  have hM0 : 0 ≤ M₀ := by grind
  set τ := ∑ S ∈ 𝔅.powerset.filter (fun S : Finset ℕ => Y₀ < ∏ p ∈ S, (p : ℝ)),
    1 / ∏ p ∈ S, (p : ℝ)
  set E₀ := Y₀ * (|KB| * (m ^ (4 * h + 2) * V)) + M₀ * (Y₀ * m)
  have hτ0 : 0 ≤ τ := by positivity
  -- the bound for one pair `(r, ℓ_i)`
  have hΛ0 : 0 ≤ Λ := (sum_nonneg fun i _ => by positivity).trans hΛ
  calc _ ≤ _ := sum_le_sum (show ∀ r ∈ Icc 1 R, |∑ u ∈ (Icc 1 N).filter (r ∣ · + 1), f u * (∑ i ∈ S with ℓ i ∣ u, b i) * H u - ∑ i ∈ S, b i * (progMain N r (ℓ i) f * modelMean 𝔅 fun T => H (∏ p ∈ T, p))| ≤ N * M₀ * (1 / r) * Λ * δ + #S * E₀ by
      intro r hr
      rw [sum_filter_mul_sum_eq, ← sum_sub_distrib]
      refine (abs_sum_le_sum_abs _ _).trans ?_
      calc _
          ≤ ∑ i ∈ S, (N * M₀ * (1 / r) * (1 / ℓ i) * δ + E₀) := by
            refine sum_le_sum fun i hi => ?_
            rw [← mul_sub, abs_mul]
            exact mul_le_of_le_one_left (abs_nonneg _) (hb i hi) |>.trans ((show ∀ r ∈ Icc 1 R, ∀ i ∈ S, |∑ u ∈ progSet N r (ℓ i), f u * H u - progMain N r (ℓ i) f * modelMean 𝔅 fun T => H (∏ p ∈ T, p)| ≤ N * M₀ * (1 / r) * (1 / ℓ i) * δ + E₀ by
                intro r hr i hi
                have hr0 : 0 < r := by grind
                have h1 := abs_sum_bandSet_sub_le hBS h𝔅 hm (N := N) hr0 (hℓ i hi) (hrℓ r hr i hi)
                  (hℓ𝔅 i hi) hf0 hf hfM hV heven hh hY₀ (fun T => H (∏ p ∈ T, p)) fun T => hH _
                have hsum : ∑ u ∈ progSet N r (ℓ i), f u * H u =
                    ∑ u ∈ progSet N r (ℓ i), f u * H (∏ p ∈ bandSet 𝔅 u, p) :=
                  by grind
                rw [hsum]
                have hX : progMain N r (ℓ i) f ≤ N * M₀ * (1 / r) * (1 / ℓ i) := by
                  rw [progMain]
                  calc _ ≤
                      _ :=
                        mul_le_mul_of_nonneg_left (sum_le_sum fun u _ => hfM u) (by positivity)
                    _ = _ := by
                      rw [sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
                      push_cast
                      field_simp
                have hX0 : 0 ≤ progMain N r (ℓ i) f := by
                  rw [progMain]
                  exact mul_nonneg (by positivity) (sum_nonneg fun u _ => hf u)
                have hNr : (N : ℝ) / ((r * ℓ i : ℕ) : ℝ) = N * (1 / r) * (1 / ℓ i) := by
                  push_cast
                  field_simp
                have hd := hδ r hr
                have hd0 : 0 ≤ |KB| * exp (-(h : ℝ)) + 2 * ∑ p ∈ 𝔅.filter (· ∣ r), (1 : ℝ) / p + τ := by
                  have : 0 ≤ ∑ p ∈ 𝔅.filter (· ∣ r), (1 : ℝ) / p := by positivity
                  positivity
                have e1 : progMain N r (ℓ i) f * (|KB| * exp (-(h : ℝ)) +
                    2 * ∑ p ∈ 𝔅.filter (· ∣ r), (1 : ℝ) / p + τ) ≤
                    N * M₀ * (1 / r) * (1 / ℓ i) * (|KB| * exp (-(h : ℝ)) +
                    2 * ∑ p ∈ 𝔅.filter (· ∣ r), (1 : ℝ) / p + τ) := mul_le_mul_of_nonneg_right hX hd0
                have e2 : M₀ * (N / ((r * ℓ i : ℕ) : ℝ) * τ) = N * M₀ * (1 / r) * (1 / ℓ i) * τ := by
                  grind
                have e3 : N * M₀ * (1 / r) * (1 / ℓ i) * (|KB| * exp (-(h : ℝ)) +
                    2 * ∑ p ∈ 𝔅.filter (· ∣ r), (1 : ℝ) / p + τ) + N * M₀ * (1 / r) * (1 / ℓ i) * τ ≤
                    N * M₀ * (1 / r) * (1 / ℓ i) * δ := by
                  rw [← mul_add]
                  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
                grind) r hr i hi)
        _ = N * M₀ * (1 / r) * δ * ∑ i ∈ S, (1 : ℝ) / ℓ i + #S * E₀ := by
            rw [sum_add_distrib, sum_const, nsmul_eq_mul, mul_sum]
            grind
        _ ≤ N * M₀ * (1 / r) * δ * Λ + #S * E₀ := by
            gcongr
        _ = _ := by ring)
    _ = N * M₀ * Λ * δ * ∑ r ∈ Icc 1 R, (1 : ℝ) / r + R * #S * E₀ := by
        rw [sum_add_distrib, sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_sum]
        congr 1
        · exact sum_congr rfl fun r _ => by ring
        · ring
    _ ≤ N * M₀ * Λ * δ * HR + R * #S * E₀ := by
        gcongr
    _ = _ := by ring
