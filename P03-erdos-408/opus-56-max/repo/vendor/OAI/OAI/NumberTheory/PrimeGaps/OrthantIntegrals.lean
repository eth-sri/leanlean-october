module

public import OAI.NumberTheory.PrimeGaps.LevelMoments
public import Mathlib.Data.Int.Star

@[expose] public section

namespace OAI.LargePrimeGaps

open Filter Set

section
variable (k n : ℕ)

def divisorMultiplicity  := (ArithmeticFunction.zeta ^ k) n

theorem divisorMultiplicity_succ :
    divisorMultiplicity (k+1) n = ∑ d ∈ n.divisors, divisorMultiplicity k d := by
  simp only [divisorMultiplicity, pow_succ, ArithmeticFunction.mul_zeta_apply]

end

theorem reciprocal_divisor_sum_le (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n) (Q : ℕ) :
    ∑ q ∈ Finset.Icc 1 Q, (∑ d ∈ q.divisors, f d) / (q : ℝ) ≤
      (∑ d ∈ Finset.Icc 1 Q, f d / (d : ℝ)) * (harmonic Q : ℝ) := by
  classical
  let s := (Finset.Icc 1 Q).sigma fun q => q.divisors
  let t := Finset.Icc 1 Q ×ˢ Finset.Icc 1 Q
  let e : (a : ℕ) × ℕ → ℕ × ℕ := fun x => (x.2, x.1/x.2)
  rw [show ∑ q ∈ Finset.Icc 1 Q, (∑ d ∈ q.divisors, f d) / q = ∑ x ∈ s, f (e x).1 / (e x).1 / (e x).2 by
      dsimp only [s]
      rw [Finset.sum_sigma]
      apply Finset.sum_congr rfl
      intro q hq
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro d hd
      have hdq := (Nat.mem_divisors.mp hd).1
      dsimp only [e]
      rw [div_div, ← Nat.cast_mul, Nat.mul_div_cancel' hdq]]
  calc
    _ = _ := by
      rw [Finset.sum_image (show Set.InjOn e s by
          rintro ⟨q,d⟩ hx ⟨q',d'⟩ hy he
          obtain ⟨hq,hd⟩ := Finset.mem_sigma.mp hx
          obtain ⟨hq',hd'⟩ := Finset.mem_sigma.mp hy
          have hqq : q = q' := by
            rw [← Nat.div_mul_cancel (show d ∣ q by grind), ← Nat.div_mul_cancel (show d' ∣ q' by grind), show q/d = q'/d' from congrArg Prod.snd he, show d = d' from congrArg Prod.fst he]
          grind)]
    _ ≤ _ :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr (by
          rintro ⟨q,d⟩ hx
          obtain ⟨hq, hd⟩ := Finset.mem_sigma.mp hx
          obtain ⟨hq1,hqQ⟩ := Finset.mem_Icc.mp hq
          obtain ⟨hdq,hq0⟩ := Nat.mem_divisors.mp hd
          have hd0 := Nat.pos_of_dvd_of_pos hdq hq1
          have hdle := Nat.le_of_dvd hq1 hdq
          have hdivpos : 0 < q/d := Nat.div_pos hdle hd0
          exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hd0, hdle.trans hqQ⟩,
            Finset.mem_Icc.mpr ⟨hdivpos, (Nat.div_le_self q d).trans hqQ⟩⟩))
        (fun x _ _ => div_nonneg (div_nonneg (hf _) (Nat.cast_nonneg _)) (Nat.cast_nonneg _))
    _ = _ := by
      simp only [t, Finset.sum_product, div_eq_mul_inv, Finset.sum_mul, Finset.mul_sum,
        harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
      rw [Finset.sum_comm]

theorem sum_divisorMultiplicity_reciprocal_le (k Q) :
    ∑ q ∈ Finset.Icc 1 Q, divisorMultiplicity k q / (q : ℝ) ≤
      harmonic Q ^ k := by
  induction k with
  | zero =>
    by_cases hQ : Q = 0
    · subst Q; simp
    · simp [divisorMultiplicity, ArithmeticFunction.one_apply, ite_div, show 1 ≤ Q from Nat.one_le_iff_ne_zero.mpr hQ]
  | succ k ih =>
    simp only [divisorMultiplicity_succ, Nat.cast_sum] at ⊢
    apply (reciprocal_divisor_sum_le (fun n => (divisorMultiplicity k n))
          (fun n => Nat.cast_nonneg _) Q).trans
    rw [pow_succ]
    exact mul_le_mul_of_nonneg_right ih (by
      simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
      positivity)

variable (f : ℕ → ℝ)

noncomputable def residueSlice (L U q c)  :=
  ∑ n ∈ (Finset.Ioc L U).filter (fun n => n % q = c), f n

noncomputable def residuePrefix (Y q c)  :=
  residueSlice f 0 Y q c
