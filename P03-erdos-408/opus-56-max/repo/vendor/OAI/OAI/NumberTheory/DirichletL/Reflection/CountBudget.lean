module

public import OAI.NumberTheory.DirichletL.Reflection.BranchCount
public import OAI.NumberTheory.DirichletL.Reflection.TruncatedSource

public section

namespace OAI.SevenEighths.InverseReflectedPhase

theorem retained_count_budget (ε δ Lscale : ℝ) (hε : 0<ε) (hδL : 0≤δ+Lscale) :
    ∃ C, 0<C ∧ ∀ Z scale, 1≤Z → scale⁻¹≤Z^Lscale →
      ((retainedDyads scale (16*Z^δ)).card:ℝ)^2≤C*Z^ε := by
  let α := ε/(1+δ+Lscale)
  have ha : 0<α := div_pos hε (by linarith)
  obtain ⟨C,hC,hcount⟩ := show ∃ C : ℝ, 0<C ∧ ∀ scale B : ℝ, ((retainedDyadicBox scale B).card:ℝ)^2≤C* max 1 (B/scale) ^α by
      refine ⟨(2+1/(α/6 *Real.log 2))^6,by positivity,?_⟩
      intro scale B
      have hR : 1≤max 1 (B/scale) := le_max_left _ _
      rw [retainedDyadicBox_card]
      push_cast
      rw [← pow_mul]
      apply (pow_le_pow_left₀ (by positivity) (OAI.CanonicalQuadraticSieve.columnDyadicLength_small_power (α/6) (by positivity) _ hR) 6).trans_eq
      rw [mul_pow,← Real.rpow_mul_natCast (lt_of_lt_of_le zero_lt_one hR).le]
      congr 2
      ring
  refine ⟨C*16^α,by positivity,?_⟩
  intro Z scale hZ hscale
  have hz := lt_of_lt_of_le zero_lt_one hZ
  have hpow : α*(δ+Lscale)≤ε := by
    have he : α*(1+δ+Lscale)=ε := by grind
    nlinarith
  calc
    _ ≤ _ := by
      apply pow_le_pow_left₀ (Nat.cast_nonneg _)
      exact_mod_cast Finset.card_filter_le _ _
    _ ≤ _ := hcount _ _
    _ ≤ _ := by
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) (show max 1 (16*Z^δ/scale)≤16*Z^(δ+Lscale) by
          apply max_le
          · linarith [Real.one_le_rpow hZ hδL]
          · rw [Real.rpow_add (lt_of_lt_of_le zero_lt_one hZ),div_eq_mul_inv,←mul_assoc]
            gcongr) ha.le) hC.le
    _ = _ := by rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg hz.le _),←Real.rpow_mul hz.le];ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hZ (by nlinarith)) (by positivity)
