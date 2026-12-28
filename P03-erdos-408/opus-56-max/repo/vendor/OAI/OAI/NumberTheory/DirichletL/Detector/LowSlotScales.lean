module

public import OAI.NumberTheory.DirichletL.Detector.LowSourceScales

public section

namespace OAI

open scoped Classical

namespace SevenEighths.ProbePhysical

local notation "O" => ActualEisensteinCubic.O

lemma elementNorm_finset_prod {ι } (F) (p : ι→O) :
    elementNorm (∏i∈F,p i)=∏i∈F,elementNorm (p i) := by
  induction F using Finset.induction_on with
  | empty => simp
  | @insert i F hi ih => simp only [Finset.prod_insert hi,elementNorm_mul,ih]

variable {K : ℕ}

lemma lowUnselectedProduct_norm_bound (ell : Fin K→ℝ)
    (hell : ∀i,0≤ell i) (hsum : ∑i,ell i≤1/6)
    (b Z) (hb : 1≤b) (hZ : 1≤Z) (slots : Fin K→Finset O)
    (hslots : ∀i x,x∈slots i→elementNorm x≤b*Z^ ell i)
    (J : Finset (Fin K)) (a : LowUnselectedTuple slots J) :
    elementNorm (∏i : J,(a i).val)≤b^K*Z^(1/6:ℝ) := by
  rw [elementNorm_finset_prod]
  calc
    _≤_ := Finset.prod_le_prod₀ (fun _ _=>by unfold elementNorm;positivity)
      (fun i _=>hslots i.val _ (a i).property)
    _=_ := by
      rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_coe,
        ←Real.rpow_sum_of_pos (lt_of_lt_of_le zero_lt_one hZ),Finset.sum_coe_sort]
    _≤_ := mul_le_mul (pow_le_pow_right₀ hb (by simpa using Finset.card_le_card (Finset.subset_univ J)))
      (Real.rpow_le_rpow_of_exponent_le hZ ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _=>hell i)).trans hsum)) (by positivity) (by positivity)

theorem eventually_original_slot_scales (C) (ell : Fin K→ℝ)
    (hell : ∀i,0≤ell i) (hsum : ∑i,ell i≤1/6) (b) (hb : 1≤b) :
    ∀ᶠ Z : ℝ in Filter.atTop,1≤Z ∧
      ∀(slots : Fin K→Finset O)(_hslots : ∀i x,x∈slots i→x≠0),
      (∀i x,x∈slots i→elementNorm x≤b*Z^ ell i)→
      ∀(J : Finset (Fin K))(a : LowUnselectedTuple slots J),
      let L := elementNorm (∏i : J,(a i).val)
      1≤Z^(23/48:ℝ)/L ∧
      1≤(Z^(23/48:ℝ)/L)^2/lowPhysicalScale C (Z^(17/48:ℝ)/L) (Z^(23/48:ℝ)/L) ∧
      ∀δ : ℝ,0≤δ→lowGramFactor C (Z^(17/48:ℝ)/L) (Z^(23/48:ℝ)/L) δ≤
        Real.sqrt (3*elementNorm C.generator/L)*Z^(3/16+ 23/96 *δ) := by
  filter_upwards [show ∀ᶠ Z : ℝ in Filter.atTop,1≤Z ∧ elementNorm C.generator≤Z^(1/8:ℝ) ∧ ∀L : ℝ,1≤L→L≤ b^K *Z^(1/6:ℝ)→ 1≤Z^(23/48:ℝ)/L ∧ 1≤(Z^(23/48:ℝ)/L)^2/lowPhysicalScale C (Z^(17/48:ℝ)/L) (Z^(23/48:ℝ)/L) ∧ ∀δ : ℝ,0≤δ→lowGramFactor C (Z^(17/48:ℝ)/L) (Z^(23/48:ℝ)/L) δ≤ Real.sqrt (3*elementNorm C.generator/L)*Z^(3/16+ 23/96 *δ:ℝ) by
      have hq := (tendsto_rpow_atTop (show 0< 1/8 by norm_num)).eventually
        (Filter.eventually_ge_atTop (elementNorm C.generator))
      have hb := (tendsto_rpow_atTop (show 0< 1/16 by norm_num)).eventually
        (Filter.eventually_ge_atTop (b^K))
      filter_upwards [Filter.eventually_ge_atTop 1,hq,hb] with Z hZ hq hb
      refine ⟨hZ,hq,?_⟩
      intro L hL hLB
      have hz : 0<Z := lt_of_lt_of_le zero_lt_one hZ
      have hLl := calc
        L≤_ := hLB
        _≤_ := mul_le_mul_of_nonneg_right hb (by positivity)
        _=Z^(11/48:ℝ) := by rw [←Real.rpow_add hz];norm_num
      obtain ⟨hy,hp,_⟩ := source_compensated_scale_admissible _ Z L (calibration_elementNorm_ge_one C) hZ hL hq hLl
      refine ⟨hy,?_,fun δ hδ=>lowGramFactor_source_bound C Z L δ hZ hL hq hLl hδ⟩
      rw [lowPhysicalScale,compensated_gram_ratio _ _ _ _ (calibration_elementNorm_pos C)
        (by positivity) (by positivity) (lt_of_lt_of_le zero_lt_one hL)]
      exact (le_div_iff₀ (mul_pos (calibration_elementNorm_pos C) (by positivity))).mpr (by simpa using hp)] with Z hZ
  refine ⟨hZ.1,?_⟩
  intro slots hslots hnorm J a
  exact hZ.2.2 _ (by
      unfold elementNorm
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Ideal.absNorm_eq_zero_iff.not.mpr
        (Ideal.span_singleton_eq_bot.not.mpr (show ∏i : J,(a i).val ≠0 from Finset.prod_ne_zero_iff.mpr (fun i _=>hslots i.val _ (a i).property)))))
    (lowUnselectedProduct_norm_bound ell hell hsum b Z hb hZ.1 slots hnorm J a)
