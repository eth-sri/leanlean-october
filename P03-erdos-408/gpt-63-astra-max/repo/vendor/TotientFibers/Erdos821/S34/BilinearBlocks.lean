module

public import OAI.NumberTheory.PrimeGaps.MultiplicativeSieve

@[expose] public section

namespace Erdos821.S34.Proofs

/-- Rational approximation gives circular separation on every integer block
of diameter at most r/2. This is the spacing input to the additive large sieve. -/
theorem rational_frequency_separation (α β : ℝ) (u d q : ℤ) (r : ℕ)
    (hr : 1 ≤ r) (hu : Nat.Coprime u.natAbs r)
    (hα : α = (u : ℝ) / r + β) (hβ : |β| ≤ 1 / (r : ℝ) ^ 2)
    (hd : d ≠ 0) (hspan : |(d : ℝ)| ≤ (r : ℝ) / 2) :
    1 / (2 * (r : ℝ)) ≤ |α * d - q| := by
  have hrpos : 0 < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
  have hrne := ne_of_gt hrpos
  have hdabs : d.natAbs < r := by
    have h : |(d : ℝ)| < (r : ℝ) := by linarith
    have hi : |d| < (r : ℤ) := by exact_mod_cast h
    have hi' : (d.natAbs : ℤ) < r := by simpa only [Int.natCast_natAbs] using hi
    exact_mod_cast hi'
  have hnum : u * d - q * (r : ℤ) ≠ 0 := by
    intro hz
    have hdiv : (r : ℤ) ∣ u * d := ⟨q, by nlinarith [hz]⟩
    have hrd := hu.symm.dvd_of_dvd_mul_left <| by
      simpa only [Int.natAbs_mul, Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr hdiv
    have hle := Nat.le_of_dvd (Int.natAbs_pos.mpr hd) hrd
    omega
  have hbase : 1 / (r : ℝ) ≤ |(u : ℝ) / r * d - q| := by
    rw [show (u : ℝ) / r * d - q = ((u * d - q * (r : ℤ) : ℤ) : ℝ) / r by
      push_cast
      field_simp, abs_div, abs_of_pos hrpos]
    exact div_le_div_of_nonneg_right (by
      exact_mod_cast Int.one_le_abs hnum) hrpos.le
  have herror : |β * (d : ℝ)| ≤ 1 / (2 * (r : ℝ)) := le_of_eq_of_le (abs_mul _ _) <| le_of_le_of_eq (mul_le_mul hβ hspan (abs_nonneg _) <| by positivity) <| by field_simp
  rw [show (u : ℝ) / r * d - q = α * d - q - β * d by rw [hα]; ring] at hbase
  have htri : |α * d - q - β * d| ≤ |α * d - q| + |β * d| := by
    simpa only [sub_zero, zero_sub, abs_neg] using abs_sub_le (α * d - q) 0 <| β * d
  have hhalf : 1 / (r : ℝ) = 2 * (1 / (2 * (r : ℝ))) := by field_simp
  linarith

open scoped Classical
open OAI.LargePrimeGaps

/-- Extend a sequence by zero into an integer interval, without changing its
sum. The origin lo is unrestricted. -/
theorem sum_interval_extension {E : Type*} [AddCommMonoid E]
    (s : Finset ℤ) (lo : ℤ) (N : ℕ)
    (hs : ∀ n ∈ s, lo ≤ n ∧ n < lo + N) (f : ℤ → E) :
    (∑ i : Fin N, if lo + (i : ℤ) ∈ s then f <| lo + (i : ℤ) else 0) =
      ∑ n ∈ s, f n := by
  let index : Fin N → ℤ := fun i => lo + (i : ℤ)
  have hinj : Function.Injective index := by
    intro i j h
    apply Fin.ext
    dsimp [index] at h
    exact_mod_cast add_left_cancel h
  have him : s ⊆ Finset.univ.image index := by
    intro n hn
    obtain ⟨hlo, hhi⟩ := hs n hn
    refine Finset.mem_image.mpr ⟨⟨(n - lo).toNat, by omega⟩, Finset.mem_univ _, ?_⟩
    dsimp [index]
    omega
  exact Eq.trans (Finset.sum_image (f := fun n => if n ∈ s then f n else 0)
        fun i _ j _ h => hinj h).symm <| by
      symm
      calc
        _ = _ := by
          simp
        _ = _ := Finset.sum_subset him fun n _ hn => by simp [hn]

/-- The prebuilt additive large sieve on an arbitrary integer interval, with
arbitrary holes in the coefficient support. -/
theorem integer_additive_large_sieve {ι : Type*} (frequencies : Finset ι) (θ : ι → ℝ)
    (D : ℕ) (hD : 0 < D)
    (hsep : ∀ i ∈ frequencies, ∀ j ∈ frequencies, i ≠ j →
      ∀ m : ℤ, 1 / (D : ℝ) ≤ |θ i - θ j - m|)
    (s : Finset ℤ) (lo : ℤ) (N : ℕ) (a : ℤ → ℂ)
    (hs : ∀ n ∈ s, lo ≤ n ∧ n < lo + N) :
    (∑ i ∈ frequencies, ‖∑ n ∈ s, a n * bvExp ((n : ℝ) * θ i)‖ ^ 2) ≤
      ((N : ℝ) + (D : ℝ) * (harmonic D : ℝ)) * (∑ n ∈ s, ‖a n‖ ^ 2) := by
  let a' : Fin N → ℂ := fun i => if lo + (i : ℤ) ∈ s then a <| lo + (i : ℤ) else 0
  have hsq : (∑ i : Fin N, ‖a' i‖ ^ 2) = ∑ n ∈ s, ‖a n‖ ^ 2 := by
    simpa [a', apply_ite] using sum_interval_extension s lo N hs (‖a ·‖ ^ 2)
  have hsum (t : ℝ) : (∑ n ∈ s, a n * bvExp ((n : ℝ) * t)) =
      bvExp ((lo : ℝ) * t) * (∑ i : Fin N, a' i * bvExp (((i : ℕ) : ℝ) * t)) := by
    calc
      _ = ∑ i : Fin N, a' i * bvExp (((lo + (i : ℤ) : ℤ) : ℝ) * t) := by
        symm
        simpa [a', ite_mul] using
          sum_interval_extension s lo N hs fun n => a n * bvExp ((n : ℝ) * t)
      _ = _ := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        push_cast
        rw [add_mul, bvExp_add]
        ring
  exact le_of_eq_of_le
    (by
      simp [*])
    <| le_of_le_of_eq (additive_large_sieve frequencies θ hD hsep N a') <| by rw [hsq]

def shortBlockStep (r : ℕ) : ℕ := (r + 1) / 2

def shortBlock (start : ℤ) (r : ℕ) (t : ℤ) : ℕ :=
  (t - start).toNat / shortBlockStep r

theorem shortBlockStep_pos (r : ℕ) (hr : 1 ≤ r) : 0 < shortBlockStep r := by
  unfold shortBlockStep
  omega

theorem shortBlock_span (start i j : ℤ) (r : ℕ) (hr : 1 ≤ r)
    (hi : start ≤ i) (hj : start ≤ j) (hblock : shortBlock start r i = shortBlock start r j) :
    |((i - j : ℤ) : ℝ)| ≤ (r : ℝ) / 2 := by
  have hstep := shortBlockStep_pos r hr
  have hmi := Nat.mod_lt (i - start).toNat hstep
  have hmj := Nat.mod_lt (j - start).toNat hstep
  have hdi := Nat.mod_add_div (i - start).toNat <| shortBlockStep r
  have hdj := Nat.mod_add_div (j - start).toNat <| shortBlockStep r
  change (i - start).toNat / shortBlockStep r = (j - start).toNat / shortBlockStep r at hblock
  rw [hblock] at hdi
  have hpi : (i : ℝ) - j ≤ (shortBlockStep r : ℝ) - 1 := by
    exact_mod_cast (show i - j ≤ (shortBlockStep r : ℤ) - 1 by omega)
  have hpj : (j : ℝ) - i ≤ (shortBlockStep r : ℝ) - 1 := by
    exact_mod_cast (show j - i ≤ (shortBlockStep r : ℤ) - 1 by omega)
  have hu : 2 * shortBlockStep r ≤ r + 1 := by unfold shortBlockStep; omega
  have hu' : 2 * (shortBlockStep r : ℝ) ≤ (r : ℝ) + 1 := by exact_mod_cast hu
  push_cast
  apply abs_le.mpr
  constructor <;> linarith

theorem shortBlock_count (s : Finset ℤ) (start : ℤ) (r : ℕ) (hr : 1 ≤ r)
    (A : ℝ) (hA : 0 ≤ A)
    (hs : ∀ t ∈ s, start ≤ t ∧ (t : ℝ) - start ≤ A) :
    (s.image (shortBlock start r) |>.card : ℝ) ≤ 2 * A / r + 1 := by
  have hrpos : 0 < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
  have hlow : r ≤ 2 * shortBlockStep r := by unfold shortBlockStep; omega
  have hlow' : (r : ℝ) ≤ 2 * (shortBlockStep r : ℝ) := by exact_mod_cast hlow
  have hindex (t : ℤ) (ht : t ∈ s) : (shortBlock start r t : ℝ) ≤ 2 * A / r := by
    obtain ⟨hstart, hbound⟩ := hs t ht
    have hoff : ((t - start).toNat : ℝ) = (t : ℝ) - start := by
      exact_mod_cast (show ((t - start).toNat : ℤ) = t - start by omega)
    have hquot : (shortBlock start r t : ℝ) * (shortBlockStep r : ℝ) ≤ A := by
      have h : (shortBlock start r t : ℝ) * (shortBlockStep r : ℝ) ≤
          ((t - start).toNat : ℝ) := by
        exact_mod_cast Nat.div_mul_le_self (t - start).toNat <| shortBlockStep r
      exact h.trans <| hoff ▸ hbound
    have hmul := mul_le_mul_of_nonneg_left hlow' <| Nat.cast_nonneg <| shortBlock start r t
    apply le_div_iff₀ hrpos |>.mpr
    nlinarith
  have hsub : s.image (shortBlock start r) ⊆ Finset.range (⌊2 * A / r⌋₊ + 1) := by
    intro b hb
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hb
    have h := Nat.le_floor <| hindex t ht
    exact Finset.mem_range.mpr <| by omega
  have hcard : (s.image (shortBlock start r) |>.card : ℝ) ≤ (⌊2 * A / r⌋₊ : ℝ) + 1 := by
    exact_mod_cast (by simpa using Finset.card_le_card hsub)
  have hfloor := Nat.floor_le <| show 0 ≤ 2 * A / (r : ℝ) by positivity
  linarith

theorem sum_filter_partition {ι κ E : Type*} [DecidableEq κ] [AddCommMonoid E]
    (s : Finset ι) (index : ι → κ) (f : ι → E) :
    (∑ i ∈ s, f i) = ∑ b ∈ s.image index, ∑ i ∈ s.filter (index · = b), f i := by
  calc
    _ = ∑ b ∈ s.image index, ∑ i ∈ s, if index i = b then f i else 0 := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i hi
      simp [Finset.mem_image_of_mem index hi]
    _ = _ := by simp only [Finset.sum_filter]

theorem norm_sum_mul_sq {ι : Type*} (s : Finset ι) (a b : ι → ℂ) :
    ‖∑ i ∈ s, a i * b i‖ ^ 2 ≤
      (∑ i ∈ s, ‖a i‖ ^ 2) * (∑ i ∈ s, ‖b i‖ ^ 2) := by
  exact pow_le_pow_left₀ (norm_nonneg _) (by
    simpa only [norm_mul] using norm_sum_le s fun i => a i * b i) 2 |>.trans
    (Finset.sum_mul_sq_le_sq_mul_sq s (‖a ·‖) (‖b ·‖))

/-- The squared frequency estimate underlying §3's integer bilinear bound. -/
theorem rational_block_large_sieve (α β : ℝ) (u : ℤ) (r : ℕ)
    (hr : 1 ≤ r) (hu : Nat.Coprime u.natAbs r)
    (hα : α = (u : ℝ) / r + β) (hβ : |β| ≤ 1 / (r : ℝ) ^ 2)
    (t : Finset ℤ) (start : ℤ) (A : ℝ) (hA : 0 ≤ A)
    (ht : ∀ v ∈ t, start ≤ v ∧ (v : ℝ) - start ≤ A)
    (s : Finset ℤ) (lo : ℤ) (N : ℕ) (a : ℤ → ℂ)
    (hs : ∀ n ∈ s, lo ≤ n ∧ n < lo + N) :
    (∑ v ∈ t, ‖∑ n ∈ s, a n * bvExp (α * n * v)‖ ^ 2) ≤
      (2 * A / r + 1) * ((N : ℝ) + 2 * r * (harmonic <| 2 * r : ℝ)) *
        (∑ n ∈ s, ‖a n‖ ^ 2) := by
  let K := (N : ℝ) + 2 * r * (harmonic <| 2 * r : ℝ)
  let E := ∑ n ∈ s, ‖a n‖ ^ 2
  have hH : 0 ≤ (harmonic <| 2 * r : ℝ) := by
    rw [harmonic_eq_sum_Icc, Rat.cast_sum]
    exact Finset.sum_nonneg fun _ _ => by
      positivity
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hE : 0 ≤ E := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hblock (b : ℕ) :
      (∑ v ∈ t.filter (shortBlock start r · = b),
        ‖∑ n ∈ s, a n * bvExp (α * n * v)‖ ^ 2) ≤ K * E := by
    have hsep : ∀ i ∈ t.filter (shortBlock start r · = b),
        ∀ j ∈ t.filter (shortBlock start r · = b), i ≠ j →
        ∀ q : ℤ, 1 / ((2 * r : ℕ) : ℝ) ≤ |α * i - α * j - q| := by
      intro i hi j hj hij q
      obtain ⟨hi, hbi⟩ := Finset.mem_filter.mp hi
      obtain ⟨hj, hbj⟩ := Finset.mem_filter.mp hj
      have h := rational_frequency_separation α β u (i - j) q r hr hu hα hβ
        (sub_ne_zero.mpr hij) <| shortBlock_span start i j r hr (ht i hi).1 (ht j hj).1
          <| hbi.trans hbj.symm
      simpa only [Nat.cast_mul, Nat.cast_ofNat, Int.cast_sub, mul_sub] using h
    have h := integer_additive_large_sieve
      (t.filter (shortBlock start r · = b)) (fun v => α * (v : ℝ))
      (2 * r) (by omega) hsep s lo N a hs
    convert h using 1
    · ring
    · simp only [K, E, Nat.cast_mul, Nat.cast_ofNat]
  exact le_trans
    (le_of_eq_of_le (sum_filter_partition t (shortBlock start r) _) <| Finset.sum_le_sum fun b _ => hblock b)
    <| le_of_eq_of_le
      (by simp)
      <| le_of_le_of_eq
        (mul_le_mul_of_nonneg_right (shortBlock_count t start r hr A hA ht) <| mul_nonneg hK hE)
        <| by ring

end Erdos821.S34.Proofs
