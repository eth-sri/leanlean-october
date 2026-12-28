module

public import OAI.NumberTheory.DirichletL.RayPrimeNormalizer
public import OAI.NumberTheory.DirichletL.Moments.AmplificationCount

@[expose] public noncomputable section

namespace OAI

open Filter

open scoped Classical ContDiff

namespace SevenEighths.CenteredMomentPrimePool

open HeckeFamily PNT.AnnularPrimeMass

def primePool (M : Ideal O) [NeZero M]
    (H : Subgroup (O ⧸ M)ˣ) (S : Finset (Ideal O)) (a b x : ℝ) : Finset (Ideal O) :=
  annularPrimeIdeals (RayQuotient.identityClass M H) a b x \ S

section

variable (M : Ideal O) [NeZero M]

variable (H : Subgroup (O ⧸ M)ˣ) (hH : RayOrthogonality.globalUnits M ≤ H)

include hH

theorem eventually_primePool_card (S) (W : ℝ → ℝ)
    (hW : ContDiff ℝ ∞ W) (hc : HasCompactSupport W) (hp : tsupport W ⊆ Set.Ioi 0)
    (hW0 : ∀ y, 0 ≤ W y) (hWne : W ≠ 0)
    (a b B) (ha : 0 < a) (hab : a ≤ b) (hB : 0 < B)
    (hsupp : Function.support W ⊆ Set.Ioo a b) (hbound : ∀ y, W y ≤ B) :
    ∃ c, 0 < c ∧ ∀ᶠ x : ℝ in atTop,
      c*x/Real.log x ≤ (primePool M H S a b x).card := by
  obtain ⟨c,hcpos,hlower⟩ := RayPrimeNormalizer.eventually_lower_bound M H hH S W hW hc hp hW0 hWne
  let D : ℝ := B*a^(-5/6 : ℝ)
  have hD : 0 < D := by positivity
  refine ⟨c/D,div_pos hcpos hD,?_⟩
  filter_upwards [hlower,eventually_gt_atTop 1] with x hlow hx
  have hx0 := zero_lt_one.trans hx
  have hu := show weightedPrimeSumDeleted (RayQuotient.identityClass M H) S W x ≤ ((annularPrimeIdeals (RayQuotient.identityClass M H) a b x \ S).card : ℝ) * (B * a^(-5/6 : ℝ)) * x^(-5/6 : ℝ) by
      rw [weightedPrimeSumDeleted_eq_annular (RayQuotient.identityClass M H) S W ha hab hsupp hx0]
      calc
        _ ≤ ∑ _P ∈ annularPrimeIdeals (RayQuotient.identityClass M H) a b x \ S, B*(a*x)^(-5/6 : ℝ) := by
          apply Finset.sum_le_sum
          intro P hP
          have hn := (norm_bounds_of_mem_annularPrimeIdeals ha.le hab hx0 (Finset.mem_sdiff.mp hP).1).1
          apply mul_le_mul (hbound _) _ (Real.rpow_nonneg (Nat.cast_nonneg _) _) hB.le
          exact Real.rpow_le_rpow_of_nonpos (mul_pos ha hx0) (by nlinarith) (by norm_num)
        _ = _ := by
          rw [Finset.sum_const,nsmul_eq_mul,Real.mul_rpow ha.le hx0.le]
          ring
  convert (div_le_iff₀ hD).mpr (le_of_mul_le_mul_right (show c*x/Real.log x *x^(-5/6 : ℝ) ≤ (primePool M H S a b x).card * D *x^(-5/6 : ℝ) by
      calc
        _ = c*(x*x^(-5/6 : ℝ))/Real.log x := by ring
        _ = _ := by rw [show x*x^(-5/6 : ℝ) = x^(1/6 : ℝ) by
            calc
              _ = x^(1 : ℝ)*x^(-5/6 : ℝ) := by simp
              _ = x^((1 : ℝ)+ -5/6) := (Real.rpow_add hx0 _ _).symm
              _ = _ := by norm_num]
        _ ≤ _ := hlow.trans hu) (Real.rpow_pos_of_pos hx0 (-5/6 : ℝ))) using 1 ; ring

end

def eligiblePool (P : Finset (Ideal O)) (R)  :=
  P.filter (fun Q => ¬Q ∣ R)
