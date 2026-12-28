module

public import OAI.NumberTheory.DirichletL.Reflection.CubeSlotSource

public section

namespace OAI.SevenEighths.InverseReflectedPhase

open IdealMobiusDivisorSum

open scoped Classical

noncomputable section

variable {σ : Type*} [Fintype σ] [DecidableEq σ]

theorem cubeAbsorbedCoefficient_small_power (rmax) (ε : ℝ) (hε : 0<ε) :
    ∃ C,0<C ∧ ∀ {σ : Type*} [Fintype σ] [DecidableEq σ]
      H,H≠0 → ∀ L w,
      (∀ i P,‖w i P‖≤1) → Fintype.card σ≤rmax →
      (∑ T : Finset σ,‖cubeAbsorbedCoefficient H L w T‖)^2≤C*(Ideal.absNorm H:ℝ)^ε := by
  let δ : ℝ := ε/(2*rmax+1)
  obtain ⟨D,hD,hd⟩ := IdealDivisorBound.ideal_divisor_small_power δ (by positivity)
  refine ⟨(2^rmax*D^rmax)^2,by positivity,?_⟩
  intro σ _ _ H hH L w hw hr
  have hn : (1:ℝ)≤Ideal.absNorm H := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (fun h => hH (Ideal.absNorm_eq_zero_iff.mp h))
  have hn0 : 0<(Ideal.absNorm H:ℝ) := lt_of_lt_of_le zero_lt_one hn
  calc
    _ ≤ (2^rmax*((idealDivisors H).card:ℝ)^rmax)^2 := by
      exact pow_le_pow_left₀ (Finset.sum_nonneg (fun _ _ => norm_nonneg _))
        (by
            calc
              _ ≤ _ :=
                Finset.sum_le_sum (fun T _ => show ‖cubeAbsorbedCoefficient H L w T‖≤((idealDivisors H).card:ℝ)^rmax by
                    rw [cubeAbsorbedCoefficient_product,norm_prod]
                    calc
                      _ ≤ ∏ i : {i // i∉T},((idealDivisors H).card:ℝ) := by
                        apply Finset.prod_le_prod₀ (fun i _ => norm_nonneg _)
                        intro i hi
                        calc
                          _ ≤ _ := norm_sum_le _ _
                          _ ≤ _ := Finset.sum_le_sum (fun P _ => hw _ _)
                          _ = (cubeDivList H (L i.val)).card := by simp
                          _ ≤ _ := Nat.cast_le.mpr (by
                              apply Finset.card_le_card
                              intro P hP
                              exact (mem_idealDivisors hH).mpr (Finset.mem_filter.mp hP).2)
                      _ = ((idealDivisors H).card:ℝ)^ Fintype.card {i // i∉T} := by simp
                      _ ≤ _ := pow_le_pow_right₀ (by exact_mod_cast Finset.card_pos.mpr ⟨1,(mem_idealDivisors hH).mpr (one_dvd H)⟩)
                        ((Fintype.card_subtype_le _).trans hr))
              _ = _ := by
                simp
              _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hr) (by positivity)) 2
    _ ≤ (2^rmax*(D* Ideal.absNorm H ^δ)^rmax)^2 := by gcongr; exact hd H hH
    _ = (2^rmax*D^rmax)^2* Ideal.absNorm H ^(δ*(rmax:ℝ)*2) := by
      have he := Real.rpow_mul_natCast hn0.le (δ*(rmax:ℝ)) 2
      norm_num only [Nat.cast_ofNat] at he
      rw [he,Real.rpow_mul_natCast hn0.le δ rmax]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn (by
        rw [div_mul_eq_mul_div,div_mul_eq_mul_div]
        apply (div_le_iff₀ (by positivity)).mpr
        nlinarith)) (by positivity)
