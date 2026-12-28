module

public import Erdos821.S34.Bilinear
public import Erdos821.S34.IntegerLargeSieve

@[expose] public section

open OAI.LargePrimeGaps

namespace Erdos821.S34.Proofs

def shortBlockStep (r)  := (r + 1) / 2

def shortBlock (start) (r) (t : ℤ)  :=
  (t - start).toNat / shortBlockStep r

theorem shortBlock_count (s : Finset ℤ) (start) (r) (hr : 1 ≤ r)
    (A : ℝ) (hA : 0 ≤ A)
    (hs : ∀ t ∈ s, start ≤ t ∧ (t : ℝ) - start ≤ A) :
    ((s.image (shortBlock start r)).card : ℝ) ≤ 2 * A / r + 1 := by
  have hrpos : 0 < (r : ℝ) := by positivity
  have hindex (t : ℤ) (ht : t ∈ s) : shortBlock start r t ≤ 2 * A / r := by
    obtain ⟨hstart, hbound⟩ := hs t ht
    have hoff : (t - start).toNat = (t : ℝ) - start := by
      exact_mod_cast by omega
    have hquot : (shortBlock start r t : ℝ) * (shortBlockStep r : ℝ) ≤ A := by
      have h : (shortBlock start r t : ℝ) * (shortBlockStep r : ℝ) ≤
          ((t - start).toNat : ℝ) := by
        exact_mod_cast Nat.div_mul_le_self (t - start).toNat (shortBlockStep r)
      linarith
    have hmul := mul_le_mul_of_nonneg_left (show (r : ℝ) ≤ 2 * (shortBlockStep r : ℝ) by exact_mod_cast (by
        unfold shortBlockStep
        omega)) (Nat.cast_nonneg (shortBlock start r t))
    apply (le_div_iff₀ hrpos).mpr
    nlinarith
  have hsub : s.image (shortBlock start r) ⊆ Finset.range (⌊2 * A / r⌋₊ + 1) := by
    intro b hb
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hb
    have h := Nat.le_floor (hindex t ht)
    grind
  have hcard : (s.image (shortBlock start r)).card ≤ (⌊2 * A / r⌋₊ : ℝ) + 1 := by
    exact_mod_cast by simpa only [Finset.card_range] using Finset.card_le_card hsub
  linarith [Nat.floor_le (show 0 ≤ 2 * A / r by positivity)]

theorem sum_filter_partition {ι κ E } [DecidableEq κ] [AddCommMonoid E]
    (s : Finset ι) (index : ι → κ) (f : ι → E) :
    ∑ i ∈ s, f i = ∑ b ∈ s.image index, ∑ i ∈ s.filter (fun i => index i = b), f i := by
  calc
    _ = ∑ b ∈ s.image index, ∑ i ∈ s, if index i = b then f i else 0 := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i hi
      have hb := Finset.mem_image_of_mem index hi
      simp [hb]
    _ = _ := by simp only [Finset.sum_filter]

/-- The squared frequency estimate underlying §3's integer bilinear bound. -/
theorem rational_block_large_sieve (α β : ℝ) (u : ℤ) (r)
    (hr : 1 ≤ r) (hu : Nat.Coprime u.natAbs r)
    (hα : α = (u : ℝ) / r + β) (hβ : |β| ≤ 1 / (r : ℝ) ^ 2)
    (t : Finset ℤ) (start : ℤ) (A) (hA : 0 ≤ A)
    (ht : ∀ v ∈ t, start ≤ v ∧ (v : ℝ) - start ≤ A)
    (s) (lo : ℤ) (N : ℕ) (a : ℤ → ℂ)
    (hs : ∀ n ∈ s, lo ≤ n ∧ n < lo + N) :
    ∑ v ∈ t, ‖∑ n ∈ s, a n * bvExp (α * n * v)‖ ^ 2 ≤
      (2 * A / r + 1) * ((N : ℝ) + 2 * r * (harmonic (2 * r) : ℝ)) *
        ∑ n ∈ s, ‖a n‖ ^ 2 := by
  let K : ℝ := N + 2 * r * harmonic (2 * r)
  let E : ℝ := ∑ n ∈ s, ‖a n‖ ^ 2
  have hH : 0 ≤ (harmonic (2 * r) : ℝ) := by
    rw [harmonic_eq_sum_Icc, Rat.cast_sum]
    positivity
  have hblock (b : ℕ) :
      ∑ v ∈ t.filter (fun v => shortBlock start r v = b),
        ‖∑ n ∈ s, a n * bvExp (α * n * v)‖ ^ 2 ≤ K * E := by
    have h := integer_additive_large_sieve
      (t.filter (fun v => shortBlock start r v = b)) (fun v => α * v)
      (2 * r) (by omega) (by
          intro i hi j hj hij q
          obtain ⟨hi, hbi⟩ := Finset.mem_filter.mp hi
          obtain ⟨hj, hbj⟩ := Finset.mem_filter.mp hj
          have h := rational_frequency_separation α β u (i - j) q r hr hu hα hβ
            (sub_ne_zero.mpr hij) (by
                have hi := (ht i hi).1
                have hj := (ht j hj).1
                have hblock := (hbi.trans hbj.symm)
                have hstep := show 0 < shortBlockStep r by
                    unfold shortBlockStep
                    omega
                have hmi := Nat.mod_lt (i - start).toNat hstep
                have hmj := Nat.mod_lt (j - start).toNat hstep
                have hdi := Nat.mod_add_div (i - start).toNat (shortBlockStep r)
                have hdj := Nat.mod_add_div (j - start).toNat (shortBlockStep r)
                change (i - start).toNat / shortBlockStep r = (j - start).toNat / shortBlockStep r at hblock
                rw [hblock] at hdi
                have hpi : i - j ≤ (shortBlockStep r : ℝ) - 1 := by
                  exact_mod_cast show i - j ≤ shortBlockStep r - 1 by omega
                have hpj : j - i ≤ (shortBlockStep r : ℝ) - 1 := by
                  exact_mod_cast show j - i ≤ shortBlockStep r - 1 by omega
                have hu' : 2 * (shortBlockStep r : ℝ) ≤ r + 1 := by exact_mod_cast (by
                    unfold shortBlockStep
                    omega)
                grind)
          grind) s lo N a hs
    grind
  calc
    _ = _ :=
      sum_filter_partition t _ _
    _ ≤ _ :=
      Finset.sum_le_sum fun b _ => hblock b
    _ = _ := by simp
    _ ≤ _ :=
      mul_le_mul_of_nonneg_right (shortBlock_count t start r hr A hA ht) (mul_nonneg (show 0 ≤ K by positivity) (show 0 ≤ E by positivity))
    _ = _ := by ring
