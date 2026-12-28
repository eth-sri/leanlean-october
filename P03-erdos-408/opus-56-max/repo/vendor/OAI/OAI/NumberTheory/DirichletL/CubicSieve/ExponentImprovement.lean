module

public import OAI.NumberTheory.DirichletL.CubicSieve.FullImprovement
public import OAI.NumberTheory.DirichletL.HeathBrownIteration

@[expose] public noncomputable section

namespace OAI.SevenEighths.CubicSieve

def enlargementExponent (ξ : ℝ)  := (6*ξ-5)/(3*ξ-1)

theorem enlarged_improved_shape (M N ξ : ℝ) (hM : 1 ≤ M) (hN : 1 ≤ N)
    (hξ : 4/3 ≤ ξ) :
    let T := max M (N^ enlargementExponent ξ)
    T+(T*N)^(2/3 : ℝ)+T^(1-ξ)*N^(2*ξ-1) ≤
      3*(M+N^ SevenEighths.HeathBrownIteration.step ξ +(M*N)^(2/3 : ℝ)) := by
  let α := enlargementExponent ξ
  let β := SevenEighths.HeathBrownIteration.step ξ
  let T := max M (N^α)
  have hN0 : 0 < N := by linarith
  have hcross : 0 ≤ (M*N)^(2/3 : ℝ) := by positivity
  have ht : T ≤ M+N^β := by
    apply max_le
    · exact le_add_of_nonneg_right (Real.rpow_nonneg hN0.le _)
    · exact (Real.rpow_le_rpow_of_exponent_le hN ((show 1 ≤ enlargementExponent ξ ∧ enlargementExponent ξ ≤ SevenEighths.HeathBrownIteration.step ξ by
        have hd : 0 < 3*ξ-1 := by linarith
        constructor
        · unfold enlargementExponent
          apply (one_le_div hd).mpr
          linarith
        · unfold enlargementExponent SevenEighths.HeathBrownIteration.step
          exact div_le_div_of_nonneg_right (by linarith) hd.le).2)).trans (le_add_of_nonneg_left (show 0 < M by linarith).le)
  have hnx : (N^α*N)^(2/3 : ℝ) = N^β := by
    conv_lhs => arg 1; arg 2; rw [← Real.rpow_one N]
    rw [← Real.rpow_add hN0, ← Real.rpow_mul hN0.le, show (enlargementExponent ξ+1)*(2/3 : ℝ) = SevenEighths.HeathBrownIteration.step ξ by
        have hd : 3*ξ-1 ≠ 0 := by linarith
        unfold enlargementExponent SevenEighths.HeathBrownIteration.step
        grind]
  have htc : (T*N)^(2/3 : ℝ) ≤ (M*N)^(2/3 : ℝ)+N^β := by
    grind
  have hts : T^(1-ξ)*N^(2*ξ-1) ≤ N^β := by
    calc
      _ ≤ _ :=
        mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hN0 α)
              (le_max_right M (N^α)) (show 1-ξ ≤ 0 by linarith)) (Real.rpow_nonneg hN0.le _)
      _ = _ := by
        rw [← Real.rpow_mul hN0.le, ← Real.rpow_add hN0, show enlargementExponent ξ*(1-ξ)+(2*ξ-1) = SevenEighths.HeathBrownIteration.step ξ by
            have hd : 3*ξ-1 ≠ 0 := by linarith
            unfold enlargementExponent SevenEighths.HeathBrownIteration.step
            grind]
  grind

theorem HasCubicExponent.improve {ξ } (h : HasCubicExponent ξ)
    (hξ : 4/3 < ξ) (hξ2 : ξ ≤ 2) :
    HasCubicExponent (SevenEighths.HeathBrownIteration.step ξ) := by
  intro ε hε
  let θ := min (ε/14) (1/4)
  have hθsmall : θ < 1/2 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  obtain ⟨C,hC,hb⟩ := h.full_improved hξ.le hξ2 θ (by positivity) hθsmall
  refine ⟨3*C, by positivity, ?_⟩
  intro M N hM hN
  let T := max M (N^ enlargementExponent ξ)
  calc
    _ ≤ _ := show sieveNorm M N ≤ sieveNorm (Max.max M (N ^ OAI.SevenEighths.CubicSieve.enlargementExponent ξ)) N by
        apply family_squared_norm_le (fun I : idealRange M => I.val)
          (fun J : idealRange N => J.val) Subtype.val_injective Subtype.val_injective (Max.max M (N ^ OAI.SevenEighths.CubicSieve.enlargementExponent ξ)) N
        · intro I
          exact ⟨(mem_idealRange.mp I.property).1, (mem_idealRange.mp I.property).2.trans (le_max_left _ _)⟩
        · intro J
          exact ⟨(mem_idealRange.mp J.property).1, (mem_idealRange.mp J.property).2.trans le_rfl⟩
    _ ≤ _ := sieveNorm_le_elementSieveNorm T N
    _ ≤ _ := hb T N (by grind) hN
    _ ≤ _ :=
      mul_le_mul_of_nonneg_left (enlarged_improved_shape M N ξ hM hN hξ.le) (by positivity)
    _ ≤ _ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (show N^(7*θ) ≤ (M*N)^ε from (Real.rpow_le_rpow_of_exponent_le hN (by grind)).trans
            (Real.rpow_le_rpow (show 0 < N by linarith).le (by nlinarith) hε.le)) hC.le) (by positivity)
    _ = _ := by ring
