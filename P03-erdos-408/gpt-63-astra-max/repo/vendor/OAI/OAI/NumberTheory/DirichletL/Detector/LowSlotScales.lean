module

public import OAI.NumberTheory.DirichletL.Detector.LowGramScale
public import OAI.NumberTheory.DirichletL.Detector.LowTupleGram
public import OAI.NumberTheory.DirichletL.Detector.GaussianPhysicalMass

@[expose] public noncomputable section

namespace OAI.SevenEighths.ProbePhysical

section

section
variable (Z : ℝ) (hZ : 0<Z)
include hZ

lemma source_scale_ratio :
    Z ^ᵣ (23/48)/Z ^ᵣ (17/48)=Z ^ᵣ (1/8) := by
  rw [←Real.rpow_sub hZ]
  norm_num

lemma source_scale_square :
    Z ^ᵣ (11/48)*Z ^ᵣ (23/48)=(Z ^ᵣ (17/48))^2 := by
  rw [←Real.rpow_add hZ,←Real.rpow_natCast,←Real.rpow_mul hZ.le]
  norm_num

end

lemma source_compensated_scale_admissible (q Z L : ℝ) (hq : 1≤q) (hZ : 1≤Z)
    (hL : 1≤L) (hql : q≤Z ^ᵣ (1/8)) (hLl : L≤Z ^ᵣ (11/48)) :
    1≤Z ^ᵣ (23/48)/L ∧
    q*Z ^ᵣ (17/48)≤Z ^ᵣ (23/48) ∧
    L*Z ^ᵣ (23/48)≤q^2*(Z ^ᵣ (17/48))^2 := by
  have hz := lt_of_lt_of_le zero_lt_one hZ
  have hl := lt_of_lt_of_le zero_lt_one hL
  constructor
  · apply le_div_iff₀ hl |>.mpr
    simpa using hLl.trans <| Real.rpow_le_rpow_of_exponent_le hZ <| show (11/48:ℝ)≤23/48 by norm_num
  constructor
  · apply le_div_iff₀ (Real.rpow_pos_of_pos hz <| 17/48) |>.mp
    rwa [source_scale_ratio Z hz]
  · exact le_trans (mul_le_mul_of_nonneg_right hLl <| by positivity) <| le_of_eq_of_le (source_scale_square Z hz) <| le_mul_of_one_le_left (by positivity) <| one_le_pow₀ hq

section
variable (q Z L δ : ℝ) (hq : 1≤q) (hZ : 1≤Z) (hL : 1≤L) (hql : q≤Z ^ᵣ (1/8)) (hLl : L≤Z ^ᵣ (11/48))
  (hδ : 0≤δ)
include hq hZ hL hql hLl hδ

lemma source_compensated_gram_scale :
    q*(Z ^ᵣ (17/48)/L)*(Z ^ᵣ (23/48)/L)/(Z ^ᵣ (23/48)/L)*
      (1+((Z ^ᵣ (23/48)/L)^2/(q*(Z ^ᵣ (17/48)/L)*(Z ^ᵣ (23/48)/L))) ^ᵣ (1/6)+
        ((Z ^ᵣ (23/48)/L)^2/(q*(Z ^ᵣ (17/48)/L)*(Z ^ᵣ (23/48)/L)))^2/(Z ^ᵣ (23/48)/L))*
      (Z ^ᵣ (23/48)/L)^δ ≤
        3*q/L*Z ^ᵣ (3/8+23/48*δ) := by
  have hz := lt_of_lt_of_le zero_lt_one hZ
  have hq0 := lt_of_lt_of_le zero_lt_one hq
  obtain ⟨_,hqp,ht⟩ := source_compensated_scale_admissible q Z L hq hZ hL hql hLl
  apply compensated_gram_scale_bound q (Z ^ᵣ (17/48)) (Z ^ᵣ (23/48)) L δ hq0
    (by positivity) (by positivity) hL hδ hqp ht |>.trans
  have hratio : Z ^ᵣ (23/48)/(q*Z ^ᵣ (17/48))≤Z ^ᵣ (1/8) := by
    rw [←source_scale_ratio Z hz]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      <| le_mul_of_one_le_left (by positivity) hq
  have hp := Real.rpow_le_rpow (by positivity : 0≤Z ^ᵣ (23/48)/(q*Z ^ᵣ (17/48))) hratio <| show 0≤(1/6:ℝ) by norm_num
  calc
    _≤3*(q*Z ^ᵣ (17/48)/L)*(Z ^ᵣ (1/8)) ^ᵣ (1/6)*(Z ^ᵣ (23/48))^δ := by gcongr
    _=3*q/L*(Z ^ᵣ (17/48)*(Z ^ᵣ (1/8)) ^ᵣ (1/6)*(Z ^ᵣ (23/48))^δ) := by ring
  rw [source_gram_power Z δ hz]

lemma source_compensated_gram_sqrt :
    Real.sqrt (q*(Z ^ᵣ (17/48)/L)*(Z ^ᵣ (23/48)/L)/(Z ^ᵣ (23/48)/L)*
      (1+((Z ^ᵣ (23/48)/L)^2/(q*(Z ^ᵣ (17/48)/L)*(Z ^ᵣ (23/48)/L))) ^ᵣ (1/6)+
        ((Z ^ᵣ (23/48)/L)^2/(q*(Z ^ᵣ (17/48)/L)*(Z ^ᵣ (23/48)/L)))^2/(Z ^ᵣ (23/48)/L))*
      (Z ^ᵣ (23/48)/L)^δ) ≤
        Real.sqrt (3*q/L)*Z ^ᵣ (3/16+23/96*δ) := by
  apply Real.sqrt_le_sqrt (source_compensated_gram_scale q Z L δ hq hZ hL hql hLl hδ) |>.trans_eq
  rw [Real.sqrt_mul <| by positivity,source_gram_sqrt_power Z δ <| lt_of_lt_of_le zero_lt_one hZ]

end

lemma lowGramFactor_source_bound (C : CalibrationData) (Z L δ : ℝ) (hZ : 1≤Z)
    (hL : 1≤L) (hql : elementNorm C.generator≤Z ^ᵣ (1/8))
    (hLl : L≤Z ^ᵣ (11/48)) (hδ : 0≤δ) :
    lowGramFactor C (Z ^ᵣ (17/48)/L) (Z ^ᵣ (23/48)/L) δ≤
      Real.sqrt (3*elementNorm C.generator/L)*Z ^ᵣ (3/16+23/96*δ) :=
  source_compensated_gram_sqrt _ Z L δ (calibration_elementNorm_ge_one C) hZ hL hql hLl hδ

lemma eventually_compensated_source_scales (C : CalibrationData) (B : ℝ) :
    ∀ᶠ Z : ℝ in Filter.atTop,1≤Z ∧ elementNorm C.generator≤Z ^ᵣ (1/8) ∧
      ∀L : ℝ,1≤L→L≤B*Z ^ᵣ (1/6)→
        1≤Z ^ᵣ (23/48)/L ∧
        1≤(Z ^ᵣ (23/48)/L)^2/lowPhysicalScale C (Z ^ᵣ (17/48)/L) (Z ^ᵣ (23/48)/L) ∧
        ∀δ : ℝ,0≤δ→lowGramFactor C (Z ^ᵣ (17/48)/L) (Z ^ᵣ (23/48)/L) δ≤
          Real.sqrt (3*elementNorm C.generator/L)*Z ^ᵣ (3/16+23/96*δ) := by
  have hq := tendsto_rpow_atTop (show 0<(1/8:ℝ) by norm_num) |>.eventually
    <| Filter.eventually_ge_atTop <| elementNorm C.generator
  have hb := tendsto_rpow_atTop (show 0<(1/16:ℝ) by norm_num) |>.eventually
    <| Filter.eventually_ge_atTop B
  filter_upwards [Filter.eventually_ge_atTop (1:ℝ),hq,hb] with Z hZ hq hb
  refine ⟨hZ,hq,?_⟩
  intro L hL hLB
  have hz := lt_of_lt_of_le zero_lt_one hZ
  have hl := lt_of_lt_of_le zero_lt_one hL
  have hLl := calc
    L≤_ := hLB
    _ ≤ Z ^ᵣ (11/48) :=
      le_of_le_of_eq (mul_le_mul_of_nonneg_right hb <| by positivity) <| by rw [←Real.rpow_add hz];norm_num
  obtain ⟨hy,hp,_⟩ := source_compensated_scale_admissible _ Z L (calibration_elementNorm_ge_one C) hZ hL hq hLl
  refine ⟨hy,?_,fun δ hδ=>lowGramFactor_source_bound C Z L δ hZ hL hq hLl hδ⟩
  rw [lowPhysicalScale,compensated_gram_ratio _ _ _ _ (calibration_elementNorm_pos C)
    (by positivity) (by positivity) hl]
  exact le_div_iff₀ (mul_pos (calibration_elementNorm_pos C) <| by positivity) |>.mpr <| by simpa using hp

end
open scoped Classical

lemma elementNorm_finset_prod {ι : Type*} (F : Finset ι) (p : ι→Eis) :
    elementNorm (∏i∈F,p i)=∏i∈F,elementNorm (p i) := by
  induction F using Finset.induction_on with
  | empty => simp
  | @insert i F hi ih => simp only [Finset.prod_insert hi,elementNorm_mul,ih]

variable {K : ℕ}

lemma lowUnselectedProduct_norm_ge_one (slots : Fin K→Finset Eis)
    (hslots : ∀i x,x∈slots i→x≠0) (J : Finset <| Fin K) (a : LowUnselectedTuple slots J) :
    1≤elementNorm (∏i : J,(a i).val) := by
  have hn : (∏i : J,(a i).val)≠0 := Finset.prod_ne_zero_iff.mpr fun i _=>hslots i.val _ (a i).property
  unfold elementNorm
  exact_mod_cast Nat.one_le_iff_ne_zero.mpr <| Ideal.absNorm_eq_zero_iff.not.mpr
    <| Ideal.span_singleton_eq_bot.not.mpr hn

variable (C : CalibrationData) (ell : Fin K→ℝ) (hell : ∀i,0≤ell i) (hsum : ∑i,ell i≤1/6)
include hell hsum

lemma lowUnselectedProduct_norm_bound
    (b Z : ℝ) (hb : 1≤b) (hZ : 1≤Z) (slots : Fin K→Finset Eis)
    (hslots : ∀i x,x∈slots i→elementNorm x≤b*Z^ell i)
    (J : Finset <| Fin K) (a : LowUnselectedTuple slots J) :
    elementNorm (∏i : J,(a i).val)≤b^K*Z ^ᵣ (1/6) := by
  have hz := lt_of_lt_of_le zero_lt_one hZ
  have hsub : ∑i∈J,ell i≤1/6 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _=>hell i) |>.trans hsum
  have hc : J.card≤K := by simpa using Finset.card_le_card <| Finset.subset_univ J
  rw [elementNorm_finset_prod]
  calc
    _≤_ := Finset.prod_le_prod₀ (fun _ _=>by unfold elementNorm;positivity)
      fun i _=>hslots i.val _ (a i).property
    _ ≤ b^K*Z ^ᵣ (1/6) :=
      le_of_eq_of_le (by
      rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_coe,
        ←Real.rpow_sum_of_pos hz,Finset.sum_coe_sort]) <| mul_le_mul (pow_le_pow_right₀ hb hc)
      (Real.rpow_le_rpow_of_exponent_le hZ hsub) (by positivity) <| by positivity

theorem eventually_original_slot_scales (b : ℝ) (hb : 1≤b) :
    ∀ᶠ Z : ℝ in Filter.atTop,1≤Z ∧
      ∀(slots : Fin K→Finset Eis)(_hslots : ∀i x,x∈slots i→x≠0),
      (∀i x,x∈slots i→elementNorm x≤b*Z^ell i)→
      ∀(J : Finset <| Fin K)(a : LowUnselectedTuple slots J),
      let L := elementNorm <| ∏i : J,(a i).val
      1≤Z ^ᵣ (23/48)/L ∧
      1≤(Z ^ᵣ (23/48)/L)^2/lowPhysicalScale C (Z ^ᵣ (17/48)/L) (Z ^ᵣ (23/48)/L) ∧
      ∀δ : ℝ,0≤δ→lowGramFactor C (Z ^ᵣ (17/48)/L) (Z ^ᵣ (23/48)/L) δ≤
        Real.sqrt (3*elementNorm C.generator/L)*Z ^ᵣ (3/16+23/96*δ) := by
  filter_upwards [eventually_compensated_source_scales C (b^K)] with Z hZ
  refine ⟨hZ.1,?_⟩
  intro slots hslots hnorm J a
  exact hZ.2.2 _ (lowUnselectedProduct_norm_ge_one slots hslots J a)
    <| lowUnselectedProduct_norm_bound ell hell hsum b Z hb hZ.1 slots hnorm J a

end OAI.SevenEighths.ProbePhysical
