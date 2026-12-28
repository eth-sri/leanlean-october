module

public import OAI.NumberTheory.DirichletL.PrimeRows.CentralSplit
public import OAI.NumberTheory.DirichletL.Detector.SelectedPrimeSums

@[expose] public noncomputable section

namespace OAI

open scoped Classical

namespace SevenEighths.ProbeCentralRepeatedChoices

open HeckeFamily HeckeInverseAmplification ProbeHighRowFamily ProbePhysical

def activeChoices {k : ℕ} (u : FreeRow) (T : Fin k→Finset PrimeIdeal)
    (W : Fin k→ℝ→ℂ) (Y : Fin k→ℝ) : Finset (∀j,T j) :=
  Finset.univ.filter (fun P=>∀j,repeatedRowPrime u (P j).val ∧
    W j (((P j).val.val.absNorm:ℝ)/Y j)≠0)

theorem active_card_subpower (N : ℕ) (eps : ℝ) (heps : 0<eps) :
    ∃C : ℝ,0<C ∧ ∀k : ℕ,k≤N → ∀(u : FreeRow) (T : Fin k→Finset PrimeIdeal)
      (W : Fin k→ℝ→ℂ) (Y : Fin k→ℝ),
      ((activeChoices u T W Y).card:ℝ)≤C*((Ideal.span {u.val}:Ideal O).absNorm:ℝ)^eps := by
  let δ := eps/(N+1)
  obtain ⟨D,hD,hdiv⟩ := IdealDivisorBound.ideal_divisor_small_power δ (by positivity)
  refine ⟨max 1 D ^N,by positivity,?_⟩
  intro k hk u T W Y
  have hU := Ideal.span_singleton_eq_bot.not.mpr u.property.1
  calc
    _ ≤ _ := by exact_mod_cast (by
        let U : Ideal O := Ideal.span {u.val}
        let f : activeChoices u T W Y→ Fin k→IdealMobiusDivisorSum.idealDivisors U :=
          fun P j=>⟨(P.val j).val.val,(IdealMobiusDivisorSum.mem_idealDivisors (Ideal.span_singleton_eq_bot.not.mpr u.property.1)).mpr
            (((Finset.mem_filter.mp P.property).2 j).1.1)⟩
        simpa  using Fintype.card_le_of_injective f (by
                intro P Q h
                apply Subtype.ext
                funext j
                apply Subtype.ext
                apply Subtype.ext
                exact congrArg (fun g=>(g j).val) h))
    _ ≤ _ := pow_le_pow_left₀ (by positivity) (hdiv _ hU) k
    _ = _ := by
      rw [mul_pow]
      congr 1
      rw [←Real.rpow_natCast,←Real.rpow_mul (by positivity)]
    _ ≤ _ := mul_le_mul ((pow_le_pow_left₀ hD.le (le_max_right 1 D) k).trans (pow_le_pow_right₀ (le_max_left 1 D) hk)) (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Ideal.absNorm_eq_zero_iff.not.mpr hU)) (by
        have hn : (k:ℝ)≤N := by exact_mod_cast hk
        have he : δ*(N+1)=eps := by grind
        nlinarith))
      (by positivity) (by positivity)

lemma sum_products_restrict {k : ℕ} (η : Character) (u : FreeRow)
    (T : Fin k→Finset PrimeIdeal) (hT : ∀j P,P∈T j→CanonicalQuadraticSieve.Supported P.val)
    (W : Fin k→ℝ→ℂ) (Y : Fin k→ℝ) (x w z : ℂ) :
    ∏j,∑P:T j,‖W j ((P.val.val.absNorm:ℝ)/Y j)*(P.val.val.absNorm:ℂ)^(z-1)*
      centralRepeatedTerm η u P.val (hT j P.val P.property) x w z‖ =
    ∑P∈activeChoices u T W Y,∏j,‖W j (((P j).val.val.absNorm:ℝ)/Y j)*((P j).val.val.absNorm:ℂ)^(z-1)*
      centralRepeatedTerm η u (P j).val (hT j (P j).val (P j).property) x w z‖ := by
  rw [Fintype.prod_sum]
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro P _ hp
  have hn : ¬∀j,repeatedRowPrime u (P j).val ∧ W j ((P j).val.val.absNorm /Y j)≠0 := by
    simpa only [activeChoices,Finset.mem_filter,Finset.mem_univ,true_and] using hp
  push Not at hn
  obtain ⟨j,hj⟩ := hn
  apply Finset.prod_eq_zero (Finset.mem_univ j)
  by_cases hr : repeatedRowPrime u (P j).val
  · simp [hj hr]
  · simp [centralRepeatedTerm,hr]
