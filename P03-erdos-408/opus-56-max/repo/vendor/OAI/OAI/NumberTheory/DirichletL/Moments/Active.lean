module

public import OAI.NumberTheory.DirichletL.Moments.Canonical
public import OAI.NumberTheory.DirichletL.Moments.FirstPoisson

@[expose] public noncomputable section

namespace OAI

open scoped Classical

local notation "O" => ActualEisensteinCubic.O

namespace SevenEighths.CenteredMomentActive

open ActualEisensteinCubic CompletedGauss ConcretePrimeRowBridge CanonicalRowCompletion CenteredMomentCanonical

def netExponent (c d)  := (c + 5 * d) % 6

theorem local_pair_reduction (P : Ideal O) [P.IsMaximal]
    (hg : goodLambda ∉ P) (hchar : ringChar (O ⧸ P) ≠ 2)
    (c d) (x) :
    (actualSextic P hg ^ c) x * star ((actualSextic P hg ^ d) x) =
      (actualSextic P hg ^ netExponent c d) x := by
  have h6 : actualSextic P hg ^ 6 = 1 := by
    rw [← actualSextic_order_six P hg hchar]
    exact pow_orderOf_eq_one _
  rw [MulChar.star_apply', ← MulChar.mul_apply]
  congr 1
  unfold netExponent
  rw [← actualSextic_order_six P hg hchar, pow_mod_orderOf,
    pow_add, pow_mul, show actualSextic P hg ^ 5 = (actualSextic P hg)⁻¹ by
        apply eq_inv_of_mul_eq_one_left
        simpa only [← pow_succ] using h6, inv_pow]

section
variable {ι : Type*} (B : Finset ι) (c d : ι → ℕ)

def activeSupport  :=
  B.filter (fun i => netExponent (c i) (d i) ≠ 0)

def principalSupport  :=
  B.filter (fun i => netExponent (c i) (d i) = 0)

theorem netExponent_ne_zero
    (i : activeSupport B c d) : netExponent (c i.val) (d i.val) ≠ 0 :=
  (Finset.mem_filter.mp i.property).2

end

theorem netExponent_lt_six (c d) : netExponent c d < 6 := Nat.mod_lt _ (by decide)

theorem principal_product_eq_mask {ι }
    (P : ι → Ideal O) [∀ i, (P i).IsMaximal] (B) (z) :
    ∏ i ∈ B, (1 : MulChar (O ⧸ P i) ℂ) (Ideal.Quotient.mk (P i) z) =
      rowCoprimeMask P B z := by
  by_cases h : ∃ i ∈ B, z ∈ P i
  · rw [rowCoprimeMask, ite_eq_left h]
    obtain ⟨i, hi, hz⟩ := h
    apply Finset.prod_eq_zero hi
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hz, MulChar.map_zero]
  · rw [rowCoprimeMask, ite_eq_right h]
    apply Finset.prod_eq_one
    intro i hi
    apply MulChar.one_apply
    let : Field (O ⧸ P i) := Ideal.Quotient.field (P i)
    apply isUnit_iff_ne_zero.mpr
    exact fun hz => h ⟨i, hi, Ideal.Quotient.eq_zero_iff_mem.mp hz⟩

variable {ι : Type*}

variable (P : ι → Ideal O) [∀ i, (P i).IsMaximal]

theorem common_ideal_pair_active
    (hg : ∀ i, goodLambda ∉ P i) (hchar : ∀ i, ringChar (O ⧸ P i) ≠ 2)
    (B) (c d)
    (hc : ∀ i ∈ B, c i ≠ 0) (hd : ∀ i ∈ B, d i ≠ 0) (z) :
    idealRowHom z (∏ i ∈ B, P i ^ c i) *
      star (idealRowHom z (∏ i ∈ B, P i ^ d i)) =
      rowCoprimeMask P (principalSupport B c d) z *
        finiteSexticRow (fun i : activeSupport B c d => P i.val)
          (fun i => hg i.val) (fun i => netExponent (c i.val) (d i.val)) z := by
  let f := fun i => (actualSextic (P i) (hg i) ^ netExponent (c i) (d i))
    (Ideal.Quotient.mk (P i) z)
  rw [show idealRowHom z (∏ i ∈ B, P i ^ c i) * star (idealRowHom z (∏ i ∈ B, P i ^ d i)) = ∏ i ∈ B, f i by
      simp only [map_prod, map_pow, star_prod, ← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro i hi
      rw [idealRowHom_prime z (P i) (hg i),
        ← MulChar.pow_apply' _ (hc i hi), ← MulChar.pow_apply' _ (hd i hi)]
      exact local_pair_reduction _ _ (hchar i) _ _ _, ← Finset.prod_filter_mul_prod_filter_not B
    (fun i => netExponent (c i) (d i) = 0) f, show ∏ i ∈ B.filter (fun i => netExponent (c i) (d i) = 0), f i = rowCoprimeMask P (principalSupport B c d) z by
        rw [← principal_product_eq_mask]
        apply Finset.prod_congr rfl
        intro i hi
        simp only [f, (Finset.mem_filter.mp hi).2, pow_zero]]
  congr 1
  exact (Finset.prod_coe_sort (s := activeSupport B c d) (f := f)).symm

theorem activePrimes_pairwise_coprime
    (hinj : Function.Injective P) (B) (c d) :
    Pairwise (Function.onFun IsCoprime (fun i : activeSupport B c d => P i.val)) := by
  intro i j hij
  apply Ideal.isCoprime_of_isMaximal
  grind
