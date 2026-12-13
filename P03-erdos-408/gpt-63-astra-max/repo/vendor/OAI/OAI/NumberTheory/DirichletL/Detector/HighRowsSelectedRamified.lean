module

public import OAI.NumberTheory.DirichletL.Detector.HighRowsHolomorphic

@[expose] public noncomputable section

namespace OAI.SevenEighths.ProbePrimePower
open scoped Classical
open ActualEisensteinCubic CompletedGauss ConcretePrimeRowBridge
variable (p : Eis) (hp : Prime p) [(⟮p⟯:EisIdeal).IsMaximal]
  (hg : goodLambda∉⟮p⟯) (hc : ringChar (Eis ⧸ ⟮p⟯)≠2)

include hc in
lemma primeGauss_actual_pow_norm (r : ℕ) (hr : r≠0) (hr6 : r<6) :
    ‖primeGauss p hp.ne_zero (actualSextic ⟮p⟯ hg^r) 1‖=
      Real.sqrt 𝒩 ⟮p⟯ := by
  let : Fintype <| Eis ⧸ ⟮p⟯ := Fintype.ofFinite _
  have hn := localGamma_norm_one p hp.ne_zero hg hc r hr hr6
  rw [localGamma,ProbePhase.normalizedTraceGauss_eq_normalizedGauss] at hn
  simp only [ProbeGauss.normalizedGauss,norm_div,Complex.norm_real,
    Real.norm_eq_abs,abs_of_nonneg <| Real.sqrt_nonneg _] at hn
  have hQ : (0:ℝ)<Ideal.absNorm ⟮p⟯ := by
    exact_mod_cast Nat.pos_of_ne_zero <| Ideal.absNorm_eq_zero_iff.not.mpr
      <| Ideal.span_singleton_eq_bot.not.mpr hp.ne_zero
  rw [show (Fintype.card <| Eis ⧸ ⟮p⟯:ℝ)=Ideal.absNorm ⟮p⟯ by
    rw [←Nat.card_eq_fintype_card];rfl] at hn
  simpa only [primeGauss,tsum_fintype,gaussSum,map_one,one_mul] using (div_eq_one_iff_eq (Real.sqrt_pos.mpr hQ).ne' |>.mp hn)

include hc in
lemma nonprincipal_kzero_norm (n j : ℕ) (hn : n<5) :
    ‖positiveScalar p hp.ne_zero (actualSextic ⟮p⟯ hg) n 0 j‖≤
      𝒩 ⟮p⟯^n*Real.sqrt 𝒩 ⟮p⟯ := by
  rw [positiveScalar_kzero,actualSextic_primePowerGauss_at_pow p hp hg hc,
    ite_eq_right (by omega : ¬6∣n+1)]
  split_ifs
  · rw [norm_mul,norm_pow,Complex.norm_natCast,primeGauss_actual_pow_norm p hp hg hc (n+1) (by omega) <| by omega]
  · simp only [norm_zero]
    positivity

include hc in
lemma nonprincipal_kone_norm (n j : ℕ) (hn : 0<n) (hn6 : n<6) :
    ‖positiveScalar p hp.ne_zero (actualSextic ⟮p⟯ hg) n 1 j‖≤
      𝒩 ⟮p⟯^(n+1) := by
  rw [positiveScalar_actual_table p hp hg hc,ite_eq_right (by decide : (1:ℕ)≠0)]
  by_cases hj : 1≤j
  · rw [ite_eq_left ⟨rfl,hj⟩,gaussValuationTable,ite_eq_right (by omega : ¬6∣n)]
    split_ifs
    · rw [norm_mul,norm_mul,norm_inv,
        Complex.norm_eq_one_of_pow_eq_one (actualSextic_neg_one_sq _ hg) <| by decide,inv_one,one_mul,
        primeGauss_actual_norm p hp.ne_zero hg hc,norm_mul,norm_pow,Complex.norm_natCast,
        primeGauss_actual_pow_norm p hp hg hc n (by omega) hn6]
      grind
    · simp only [mul_zero,norm_zero]
      positivity
  · simp [*]

include hc in
lemma even_base_kzero_norm (m j : ℕ) (hj : j<6) :
    ‖positiveScalar p hp.ne_zero (actualSextic ⟮p⟯ hg) 5 0 <| j+6*m‖≤
      if m=0 then 𝒩 ⟮p⟯^5 else 𝒩 ⟮p⟯^6 := by
  have he := row_even_kzero p hp hg hc 0 m j hj
  norm_num only [Nat.mul_zero,zero_add] at he
  rw [he]
  by_cases hm : m=0
  · subst m
    norm_num only [Nat.reduceLeDiff,ite_false,ite_true,and_true]
    split_ifs <;> simp [norm_pow]
  · rw [ite_eq_left <| by omega,ite_eq_right hm,norm_mul,norm_pow,Complex.norm_natCast]
    have hQ1 : (1:ℝ)≤Ideal.absNorm ⟮p⟯ := by
      have hh := SmoothMobiusCorrection.prime_norm_two_le
        ⟨⟮p⟯,Ideal.prime_span_singleton_iff.mpr hp⟩
      change 2≤Ideal.absNorm ⟮p⟯ at hh
      exact_mod_cast (by omega : 1≤Ideal.absNorm ⟮p⟯)
    have hsub : ‖(Ideal.absNorm ⟮p⟯:ℂ)-1‖=𝒩 ⟮p⟯-1 := by
      rw [←Complex.ofReal_natCast,←Complex.ofReal_one,←Complex.ofReal_sub,Complex.norm_real,
        Real.norm_eq_abs,abs_of_nonneg <| by linarith]
    exact mul_le_mul_of_nonneg_left (by linarith) <| by positivity

include hc in
lemma even_base_kone_zero (j : ℕ) (hj : j<6) :
    positiveScalar p hp.ne_zero (actualSextic ⟮p⟯ hg) 5 1 j=0 := by
  rw [positiveScalar_actual_table p hp hg hc,ite_eq_right (by decide : (1:ℕ)≠0)]
  by_cases hj1 : 1≤j
  · rw [ite_eq_left ⟨rfl,hj1⟩,gaussValuationTable,ite_eq_right (by decide : ¬6∣5),
      ite_eq_right (by omega : j-1≠5),mul_zero]
  · rw [ite_eq_right <| by omega]

end OAI.SevenEighths.ProbePrimePower

namespace OAI.SevenEighths.ProbeEuler
open scoped Classical
open ActualEisensteinCubic CompletedGauss ConcretePrimeRowBridge ProbePrimePower
variable (p : Eis) (hp : Prime p) [(⟮p⟯:EisIdeal).IsMaximal]
  (hg : goodLambda∉⟮p⟯) (hc : ringChar (Eis ⧸ ⟮p⟯)≠2)

lemma pow_mul_sqrt (Q : ℝ) (hQ : 0<Q) (n : ℕ) : Q^n*Real.sqrt Q=Q^((n:ℝ)+1/2) := by
  rw [Real.rpow_add hQ,Real.rpow_natCast,Real.sqrt_eq_rpow]

section
variable (eta a rho x w z : ℂ) (heta : ‖eta‖≤1) (ha : ‖a‖≤1) (hρ : rho^6=1)
include heta ha hρ

include hc in
lemma sourceRowTerm_norm_from_scalar (j e l k m : ℕ) (nu : ℝ)
    (hs : ‖sourceScalar p hp hg (e+3*l) k <| j+6*m‖≤2*𝒩 ⟮p⟯^nu)
    (he : nu-(x.re+1/2)*(e:ℝ)-(1+3*x.re)*(l:ℝ)-w.re*(k:ℝ)-6*z.re*(m:ℝ)≤0) :
    ‖sourceRowTerm p hp hg eta a rho x w z j e l k m‖≤2 := by
  have hQ2 : (2:ℝ)≤Ideal.absNorm ⟮p⟯ := by exact_mod_cast SmoothMobiusCorrection.prime_norm_two_le ⟨_,(Ideal.prime_span_singleton_iff.mpr hp)⟩
  have hQ : (0:ℝ)<Ideal.absNorm ⟮p⟯ := by linarith
  rw [sourceRowTerm,norm_mul,norm_div,norm_pow,norm_pow,Complex.norm_eq_one_of_pow_eq_one hρ (by decide : (6:ℕ)≠0),one_pow,one_pow,div_self (by norm_num : (1:ℝ)≠0),one_mul]
  apply sourceWeightedScalar_norm_le _ hQ eta a _ _ _ x w z _ heta ha
    (localGamma_norm_one p hp.ne_zero hg hc 1 (by decide) <| by decide)
    (by rw [norm_star];exact localGamma_norm_one p hp.ne_zero hg hc 3 (by decide) <| by decide)
    (Complex.norm_eq_one_of_pow_eq_one (actualSextic_neg_one_sq _ hg) <| by decide) e l k m |>.trans
  calc
    _ ≤ 2*𝒩 ⟮p⟯^(nu-(x.re+1/2)*(e:ℝ)-(1+3*x.re)*(l:ℝ)-w.re*(k:ℝ)-6*z.re*(m:ℝ)) :=
      le_of_le_of_eq (mul_le_mul_of_nonneg_right hs <| by positivity) <| by
      rw [mul_assoc,←Real.rpow_add hQ]
      congr 2
      ring
    _ ≤ 2 := by
      have hh := Real.rpow_le_one_of_one_le_of_nonpos (show (1:ℝ)≤Ideal.absNorm ⟮p⟯ by linarith) he
      linarith

include hc in
theorem sourceRowTerm_first_base
    (hx : (51/100:ℝ)≤x.re) (_hw : -(1/100:ℝ)≤w.re) (hz : (17/50:ℝ)≤z.re)
    (hxw : 1≤x.re+w.re) (j e l k m : ℕ) (hj : j<6) (hk : k≤1)
    (hf : e=0 ∧ l=2 ∨ e=1 ∧ l=0 ∨ e=0 ∧ l=1 ∨ e=1 ∧ l=1) :
    ‖sourceRowTerm p hp hg eta a rho x w z j e l k m‖≤2 := by
  let Q : ℝ := Ideal.absNorm ⟮p⟯
  have hQ : 0<Q := by
    dsimp only [Q]
    exact_mod_cast Nat.pos_of_ne_zero <| Ideal.absNorm_eq_zero_iff.not.mpr
      <| Ideal.span_singleton_eq_bot.not.mpr hp.ne_zero
  have hm0 : (0:ℝ)≤m := Nat.cast_nonneg m
  have hzm : 0≤6*z.re*(m:ℝ) := by positivity
  have hzm1 (hm : m≠0) : 6*z.re≤6*z.re*(m:ℝ) := by
    have hm1 : (1:ℝ)≤m := by exact_mod_cast (by omega : 1≤m)
    nlinarith
  have hrelax (v : ℝ) : Q^v≤2*Q^v := by nlinarith [Real.rpow_nonneg hQ.le v]
  have hz0 (t k : ℕ) (ht : t≠0) : sourceScalar p hp hg t k (j+6*m)=
      positiveScalar p hp.ne_zero (actualSextic ⟮p⟯ hg) (t-1) k (j+6*m) := by
    rw [sourceScalar,ite_eq_right ht]
  rcases hf with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hk with rfl|rfl
    · by_cases hm : m=0
      · apply sourceRowTerm_norm_from_scalar p hp hg hc eta a rho x w z heta ha hρ j 0 2 0 m 5
        · have hs := even_base_kzero_norm p hp hg hc m j hj
          rw [ite_eq_left hm] at hs
          simpa only [Nat.reduceMul,Nat.reduceAdd,hz0 6 0 <| by decide,Nat.reduceSub,Real.rpow_natCast,Real.rpow_ofNat] using
            hs.trans <| show Q^5≤2*Q^5 by nlinarith [pow_nonneg hQ.le 5]
        · norm_num only [Nat.cast_zero,Nat.cast_ofNat,mul_zero,mul_one,sub_zero]
          linarith
      · apply sourceRowTerm_norm_from_scalar p hp hg hc eta a rho x w z heta ha hρ j 0 2 0 m 6
        · have hs := even_base_kzero_norm p hp hg hc m j hj
          rw [ite_eq_right hm] at hs
          simpa only [Nat.reduceMul,Nat.reduceAdd,hz0 6 0 <| by decide,Nat.reduceSub,Real.rpow_natCast,Real.rpow_ofNat] using
            hs.trans <| show Q^6≤2*Q^6 by nlinarith [pow_nonneg hQ.le 6]
        · norm_num only [Nat.cast_zero,Nat.cast_ofNat,mul_zero,mul_one,sub_zero]
          nlinarith [hzm1 hm]
    · by_cases hm : m=0
      · subst m
        simp only [sourceRowTerm,sourceScalar,Nat.reduceMul,Nat.reduceAdd,Nat.reduceSub,
          Nat.reduceEqDiff,ite_false,mul_zero,add_zero,even_base_kone_zero p hp hg hc j hj,
          sourceWeightedScalar,zero_mul,mul_zero,norm_zero]
        norm_num
      · apply sourceRowTerm_norm_from_scalar p hp hg hc eta a rho x w z heta ha hρ j 0 2 1 m 6
        · have hs := nonprincipal_kone_norm p hp hg hc 5 (j+6*m) (by decide) <| by decide
          simpa only [Nat.reduceMul,Nat.reduceAdd,hz0 6 1 <| by decide,Nat.reduceSub,Real.rpow_natCast,Real.rpow_ofNat] using
            hs.trans <| show Q^6≤2*Q^6 by nlinarith [pow_nonneg hQ.le 6]
        · norm_num only [Nat.cast_zero,Nat.cast_ofNat,mul_zero,mul_one,sub_zero]
          nlinarith [hzm1 hm]
  · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hk with rfl|rfl
    · apply sourceRowTerm_norm_from_scalar p hp hg hc eta a rho x w z heta ha hρ j 1 0 0 m <| 1/2
      · have hs := nonprincipal_kzero_norm p hp hg hc 0 (j+6*m) <| by decide
        simp only [pow_zero,one_mul,Real.sqrt_eq_rpow] at hs
        simpa only [Nat.reduceMul,Nat.reduceAdd,hz0 1 0 <| by decide,Nat.reduceSub] using hs.trans <| hrelax <| 1/2
      · norm_num only [Nat.cast_zero,Nat.cast_one,mul_zero,mul_one,sub_zero]
        linarith
    · apply sourceRowTerm_norm_from_scalar p hp hg hc eta a rho x w z heta ha hρ j 1 0 1 m <| 3/2
      · have hs := positiveScalar_norm_le p hp hg hc 0 1 (j+6*m) <| by decide
        simp only [Nat.zero_add,pow_one] at hs
        have he : 2*Q*Real.sqrt Q=2*Q ^ᵣ (3/2) := by
          have ht := pow_mul_sqrt Q hQ 1
          norm_num at ht
          rw [mul_assoc,ht]
        rw [he] at hs
        simpa only [Nat.reduceMul,Nat.reduceAdd,hz0 1 1 <| by decide,Nat.reduceSub] using hs
      · norm_num only [Nat.cast_zero,Nat.cast_one,mul_zero,mul_one,sub_zero]
        linarith
  · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hk with rfl|rfl
    · apply sourceRowTerm_norm_from_scalar p hp hg hc eta a rho x w z heta ha hρ j 0 1 0 m <| 5/2
      · have hs := nonprincipal_kzero_norm p hp hg hc 2 (j+6*m) <| by decide
        rw [pow_mul_sqrt _ hQ] at hs
        norm_num only [Nat.cast_ofNat] at hs
        convert hs.trans <| hrelax <| 5/2 using 1 ;
          simp only [sourceScalar,Nat.reduceMul,Nat.reduceAdd,Nat.reduceEqDiff,ite_false,Nat.reduceSub]
      · norm_num only [Nat.cast_zero,Nat.cast_one,mul_zero,mul_one,sub_zero]
        linarith
    · apply sourceRowTerm_norm_from_scalar p hp hg hc eta a rho x w z heta ha hρ j 0 1 1 m 3
      · have hs := nonprincipal_kone_norm p hp hg hc 2 (j+6*m) (by decide) <| by decide
        simpa only [Nat.reduceMul,Nat.reduceAdd,hz0 3 1 <| by decide,Nat.reduceSub,Real.rpow_natCast,Real.rpow_ofNat] using
          hs.trans <| show Q^3≤2*Q^3 by nlinarith [pow_nonneg hQ.le 3]
      · norm_num only [Nat.cast_zero,Nat.cast_one,mul_zero,mul_one,sub_zero]
        linarith
  · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hk with rfl|rfl
    · apply sourceRowTerm_norm_from_scalar p hp hg hc eta a rho x w z heta ha hρ j 1 1 0 m <| 7/2
      · have hs := nonprincipal_kzero_norm p hp hg hc 3 (j+6*m) <| by decide
        rw [pow_mul_sqrt _ hQ] at hs
        norm_num only [Nat.cast_ofNat] at hs
        convert hs.trans <| hrelax <| 7/2 using 1 ;
          simp only [sourceScalar,Nat.reduceMul,Nat.reduceAdd,Nat.reduceEqDiff,ite_false,Nat.reduceSub]
      · norm_num only [Nat.cast_zero,Nat.cast_one,mul_zero,mul_one,sub_zero]
        linarith
    · apply sourceRowTerm_norm_from_scalar p hp hg hc eta a rho x w z heta ha hρ j 1 1 1 m 4
      · have hs := nonprincipal_kone_norm p hp hg hc 3 (j+6*m) (by decide) <| by decide
        simpa only [Nat.reduceMul,Nat.reduceAdd,hz0 4 1 <| by decide,Nat.reduceSub,Real.rpow_natCast,Real.rpow_ofNat] using
          hs.trans <| show Q^4≤2*Q^4 by nlinarith [pow_nonneg hQ.le 4]
      · norm_num only [Nat.cast_zero,Nat.cast_one,mul_zero,mul_one,sub_zero]
        linarith

end

section
variable (Q : ℝ) (hQ : 4≤Q)
include hQ

lemma first_region_V_half (z : ℂ) (hz : (17/50:ℝ)≤z.re) :
    ‖coordV Q z‖≤1/2 := by
  rw [coordV_norm Q <| by linarith]
  exact rpow_le_half Q _ hQ <| by linarith

lemma first_region_R_half (a x z : ℂ) (ha : ‖a‖≤1)
    (hx : (51/100:ℝ)≤x.re) (hz : (17/50:ℝ)≤z.re) :
    ‖evenRatio Q a ((Q:ℂ)^(-x)) <| coordV Q z‖≤1/2 := by
  rw [evenRatio_eq_coordR Q <| by linarith]
  apply coordR_norm_le Q (by linarith) (a^2) x z (by simp [*]) |>.trans
  exact rpow_le_half Q _ hQ <| by linarith

end

variable (eta a rho x w z : ℂ)

section
variable (hQ : (4:ℝ)≤Ideal.absNorm ⟮p⟯) (heta : ‖eta‖≤1) (ha : ‖a‖≤1) (hρ : rho^6=1)
  (hx : (51/100:ℝ)≤x.re) (hw : -(1/100:ℝ)≤w.re) (hz : (17/50:ℝ)≤z.re) (hxw : 1≤x.re+w.re)
include hQ heta ha hρ hx hw hz hxw

include hc in
lemma rowBaseFinite_first_region (j e l : ℕ) (hj : j<6)
    (hf : e=0 ∧ l=2 ∨ e=1 ∧ l=0 ∨ e=0 ∧ l=1 ∨ e=1 ∧ l=1) :
    ‖rowBaseFinite p hp hg eta a ((Ideal.absNorm ⟮p⟯:ℂ)^(-x))
      ((Ideal.absNorm ⟮p⟯:ℂ)^(-w)) (coordV (Ideal.absNorm ⟮p⟯) z)
      rho j e l‖≤16 := by
  have hv := ProbeLocal.inv_one_sub_norm_le_two _ <| first_region_V_half _ hQ z hz
  have ht' (k : Fin 2) (m : ℕ) :
      ‖rowMarkedTerm p hp hg eta a ((Ideal.absNorm ⟮p⟯:ℂ)^(-x))
        ((Ideal.absNorm ⟮p⟯:ℂ)^(-w)) (coordV (Ideal.absNorm ⟮p⟯) z)
        rho j e l k.val m‖≤2 := by
    rw [←sourceRowTerm_pos p hp hg eta a rho x w z j e l k.val m <| by rcases hf with h|h|h|h <;> omega]
    exact sourceRowTerm_first_base p hp hg hc eta a rho x w z heta ha hρ hx hw hz hxw
      j e l k.val m hj (by omega) hf
  unfold rowBaseFinite
  apply norm_sum_le _ _ |>.trans
  calc
    _ ≤ ∑ _k : Fin 2,(8:ℝ) := by
      apply Finset.sum_le_sum
      intro k hk
      apply norm_add_le _ _ |>.trans
      have hab := norm_add_le _ _ |>.trans <| add_le_add (ht' k 0) <| ht' k 1
      have hd : ‖rowMarkedTerm p hp hg eta a ((Ideal.absNorm ⟮p⟯:ℂ)^(-x))
          ((Ideal.absNorm ⟮p⟯:ℂ)^(-w)) (coordV (Ideal.absNorm ⟮p⟯) z)
          rho j e l k.val 2/(1-coordV (Ideal.absNorm ⟮p⟯) z)‖≤4 := by
        rw [div_eq_mul_inv,norm_mul]
        exact mul_le_mul (ht' k 2) hv (norm_nonneg _) (by norm_num) |>.trans_eq <| by norm_num
      linarith
    _ = _ := by norm_num

variable (j : ℕ) (hj : j<6)
include hj

include hc in
theorem rowClosedMarked_first_region :
    ‖rowClosedMarked p hp hg eta a ((Ideal.absNorm ⟮p⟯:ℂ)^(-x))
      ((Ideal.absNorm ⟮p⟯:ℂ)^(-w)) (coordV (Ideal.absNorm ⟮p⟯) z) rho j‖≤128 := by
  have h02 := rowBaseFinite_first_region p hp hg hc eta a rho x w z hQ heta ha hρ hx hw hz hxw j 0 2 hj <| by omega
  have h10 := rowBaseFinite_first_region p hp hg hc eta a rho x w z hQ heta ha hρ hx hw hz hxw j 1 0 hj <| by omega
  have h01 := rowBaseFinite_first_region p hp hg hc eta a rho x w z hQ heta ha hρ hx hw hz hxw j 0 1 hj <| by omega
  have h11 := rowBaseFinite_first_region p hp hg hc eta a rho x w z hQ heta ha hρ hx hw hz hxw j 1 1 hj <| by omega
  have hr := ProbeLocal.inv_one_sub_norm_le_two _ <| first_region_R_half _ hQ a x z ha hx hz
  simp only [Complex.ofReal_natCast] at hr
  unfold rowClosedMarked
  rw [div_eq_mul_inv,norm_mul]
  apply mul_le_mul_of_nonneg_right
    (norm_add_le _ _ |>.trans <| add_le_add
      (norm_add_le _ _ |>.trans <| add_le_add
        (norm_add_le _ _ |>.trans <| add_le_add h02 h10) h01) h11) (norm_nonneg _) |>.trans
  nlinarith

include hc in
theorem ramifiedClosed_first_region_bound :
    ‖ramifiedClosed p hp hg eta a rho x w z j‖≤193 := by
  have hb := rowClosedMarked_first_region p hp hg hc eta a rho x w z hQ heta ha hρ hx hw hz hxw j hj
  have hv := first_region_V_half _ hQ z hz
  have hs := norm_sub_le (1:ℂ) <| coordV (Ideal.absNorm ⟮p⟯) z
  simp only [norm_one] at hs
  unfold ramifiedClosed
  apply norm_add_le _ _ |>.trans
  rw [norm_one,norm_mul]
  have hm := mul_le_mul (show ‖1-coordV (Ideal.absNorm ⟮p⟯) z‖≤3/2 by linarith)
    hb (norm_nonneg _) (by norm_num : (0:ℝ)≤3/2)
  linarith

end

section
variable (heta : ‖eta‖≤1) (ha : ‖a‖≤1) (hρ : rho^6=1)
include heta ha hρ

include hc in
lemma sourceRowTerm_norm_from_scalar_power (j e l k m : ℕ) (nu B : ℝ)
    (hs : ‖sourceScalar p hp hg (e+3*l) k <| j+6*m‖≤2*𝒩 ⟮p⟯^nu)
    (he : nu-(x.re+1/2)*(e:ℝ)-(1+3*x.re)*(l:ℝ)-w.re*(k:ℝ)-6*z.re*(m:ℝ)≤B) :
    ‖sourceRowTerm p hp hg eta a rho x w z j e l k m‖≤2*𝒩 ⟮p⟯^B := by
  have hQ2 : (2:ℝ)≤Ideal.absNorm ⟮p⟯ := by exact_mod_cast SmoothMobiusCorrection.prime_norm_two_le ⟨_,(Ideal.prime_span_singleton_iff.mpr hp)⟩
  have hQ : (0:ℝ)<Ideal.absNorm ⟮p⟯ := by linarith
  rw [sourceRowTerm,norm_mul,norm_div,norm_pow,norm_pow,Complex.norm_eq_one_of_pow_eq_one hρ (by decide : (6:ℕ)≠0),one_pow,one_pow,div_self (by norm_num : (1:ℝ)≠0),one_mul]
  apply sourceWeightedScalar_norm_le _ hQ eta a _ _ _ x w z _ heta ha
    (localGamma_norm_one p hp.ne_zero hg hc 1 (by decide) <| by decide)
    (by rw [norm_star];exact localGamma_norm_one p hp.ne_zero hg hc 3 (by decide) <| by decide)
    (Complex.norm_eq_one_of_pow_eq_one (actualSextic_neg_one_sq _ hg) <| by decide) e l k m |>.trans
  calc
    _ ≤ 2*𝒩 ⟮p⟯^(nu-(x.re+1/2)*(e:ℝ)-(1+3*x.re)*(l:ℝ)-w.re*(k:ℝ)-6*z.re*(m:ℝ)) :=
      le_of_le_of_eq (mul_le_mul_of_nonneg_right hs <| by positivity) <| by
      rw [mul_assoc,←Real.rpow_add hQ]
      congr 2
      ring
    _ ≤ _ := by
      gcongr <;> linarith

include hc in
theorem sourceRowTerm_selected_base
    (hx : (7/8:ℝ)≤x.re) (_hw : (1/2:ℝ)≤w.re) (hz : (17/50:ℝ)≤z.re)
    (j e l k m : ℕ) (hj : j<6) (hk : k≤1)
    (hf : e=0 ∧ l=2 ∨ e=1 ∧ l=0 ∨ e=0 ∧ l=1 ∨ e=1 ∧ l=1) :
    ‖sourceRowTerm p hp hg eta a rho x w z j e l k m‖≤2*𝒩 ⟮p⟯^(-x.re+max (1-w.re) 0) := by
  let Q : ℝ := Ideal.absNorm ⟮p⟯
  have hQ : 0<Q := by
    dsimp only [Q]
    exact_mod_cast Nat.pos_of_ne_zero <| Ideal.absNorm_eq_zero_iff.not.mpr
      <| Ideal.span_singleton_eq_bot.not.mpr hp.ne_zero
  have hm0 : (0:ℝ)≤m := Nat.cast_nonneg m
  have hb0 : (0:ℝ)≤max (1-w.re) 0 := le_max_right _ _
  have hb1 : 1-w.re≤max (1-w.re) 0 := le_max_left _ _
  have hzm : 0≤6*z.re*(m:ℝ) := by positivity
  have hzm1 (hm : m≠0) : 6*z.re≤6*z.re*(m:ℝ) := by
    have hm1 : (1:ℝ)≤m := by exact_mod_cast (by omega : 1≤m)
    nlinarith
  have hrelax (v : ℝ) : Q^v≤2*Q^v := by nlinarith [Real.rpow_nonneg hQ.le v]
  have hz0 (t k : ℕ) (ht : t≠0) : sourceScalar p hp hg t k (j+6*m)=
      positiveScalar p hp.ne_zero (actualSextic ⟮p⟯ hg) (t-1) k (j+6*m) := by
    rw [sourceScalar,ite_eq_right ht]
  rcases hf with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hk with rfl|rfl
    · by_cases hm : m=0
      · apply sourceRowTerm_norm_from_scalar_power p hp hg hc eta a rho x w z heta ha hρ j 0 2 0 m 5 <| -x.re+max (1-w.re) 0
        · have hs := even_base_kzero_norm p hp hg hc m j hj
          rw [ite_eq_left hm] at hs
          simpa only [Nat.reduceMul,Nat.reduceAdd,hz0 6 0 <| by decide,Nat.reduceSub,Real.rpow_natCast,Real.rpow_ofNat] using
            hs.trans <| show Q^5≤2*Q^5 by nlinarith [pow_nonneg hQ.le 5]
        · norm_num only [Nat.cast_zero,Nat.cast_ofNat,mul_zero,mul_one,sub_zero]
          linarith
      · apply sourceRowTerm_norm_from_scalar_power p hp hg hc eta a rho x w z heta ha hρ j 0 2 0 m 6 <| -x.re+max (1-w.re) 0
        · have hs := even_base_kzero_norm p hp hg hc m j hj
          rw [ite_eq_right hm] at hs
          simpa only [Nat.reduceMul,Nat.reduceAdd,hz0 6 0 <| by decide,Nat.reduceSub,Real.rpow_natCast,Real.rpow_ofNat] using
            hs.trans <| show Q^6≤2*Q^6 by nlinarith [pow_nonneg hQ.le 6]
        · norm_num only [Nat.cast_zero,Nat.cast_ofNat,mul_zero,mul_one,sub_zero]
          nlinarith [hzm1 hm]
    · by_cases hm : m=0
      · subst m
        simp only [sourceRowTerm,sourceScalar,Nat.reduceMul,Nat.reduceAdd,Nat.reduceSub,
          Nat.reduceEqDiff,ite_false,mul_zero,add_zero,even_base_kone_zero p hp hg hc j hj,
          sourceWeightedScalar,zero_mul,mul_zero,norm_zero]
        positivity
      · apply sourceRowTerm_norm_from_scalar_power p hp hg hc eta a rho x w z heta ha hρ j 0 2 1 m 6 <| -x.re+max (1-w.re) 0
        · have hs := nonprincipal_kone_norm p hp hg hc 5 (j+6*m) (by decide) <| by decide
          simpa only [Nat.reduceMul,Nat.reduceAdd,hz0 6 1 <| by decide,Nat.reduceSub,Real.rpow_natCast,Real.rpow_ofNat] using
            hs.trans <| show Q^6≤2*Q^6 by nlinarith [pow_nonneg hQ.le 6]
        · norm_num only [Nat.cast_zero,Nat.cast_ofNat,mul_zero,mul_one,sub_zero]
          nlinarith [hzm1 hm]
  · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hk with rfl|rfl
    · apply sourceRowTerm_norm_from_scalar_power p hp hg hc eta a rho x w z heta ha hρ j 1 0 0 m (1/2) <| -x.re+max (1-w.re) 0
      · have hs := nonprincipal_kzero_norm p hp hg hc 0 (j+6*m) <| by decide
        simp only [pow_zero,one_mul,Real.sqrt_eq_rpow] at hs
        simpa only [Nat.reduceMul,Nat.reduceAdd,hz0 1 0 <| by decide,Nat.reduceSub] using hs.trans <| hrelax <| 1/2
      · norm_num only [Nat.cast_zero,Nat.cast_one,mul_zero,mul_one,sub_zero]
        linarith
    · apply sourceRowTerm_norm_from_scalar_power p hp hg hc eta a rho x w z heta ha hρ j 1 0 1 m (3/2) <| -x.re+max (1-w.re) 0
      · have hs := positiveScalar_norm_le p hp hg hc 0 1 (j+6*m) <| by decide
        simp only [Nat.zero_add,pow_one] at hs
        have he : 2*Q*Real.sqrt Q=2*Q ^ᵣ (3/2) := by
          have ht := pow_mul_sqrt Q hQ 1
          norm_num at ht
          rw [mul_assoc,ht]
        rw [he] at hs
        simpa only [Nat.reduceMul,Nat.reduceAdd,hz0 1 1 <| by decide,Nat.reduceSub] using hs
      · norm_num only [Nat.cast_zero,Nat.cast_one,mul_zero,mul_one,sub_zero]
        linarith
  · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hk with rfl|rfl
    · apply sourceRowTerm_norm_from_scalar_power p hp hg hc eta a rho x w z heta ha hρ j 0 1 0 m (5/2) <| -x.re+max (1-w.re) 0
      · have hs := nonprincipal_kzero_norm p hp hg hc 2 (j+6*m) <| by decide
        rw [pow_mul_sqrt _ hQ] at hs
        norm_num only [Nat.cast_ofNat] at hs
        convert hs.trans <| hrelax <| 5/2 using 1 ;
          simp only [sourceScalar,Nat.reduceMul,Nat.reduceAdd,Nat.reduceEqDiff,ite_false,Nat.reduceSub]
      · norm_num only [Nat.cast_zero,Nat.cast_one,mul_zero,mul_one,sub_zero]
        linarith
    · apply sourceRowTerm_norm_from_scalar_power p hp hg hc eta a rho x w z heta ha hρ j 0 1 1 m 3 <| -x.re+max (1-w.re) 0
      · have hs := nonprincipal_kone_norm p hp hg hc 2 (j+6*m) (by decide) <| by decide
        simpa only [Nat.reduceMul,Nat.reduceAdd,hz0 3 1 <| by decide,Nat.reduceSub,Real.rpow_natCast,Real.rpow_ofNat] using
          hs.trans <| show Q^3≤2*Q^3 by nlinarith [pow_nonneg hQ.le 3]
      · norm_num only [Nat.cast_zero,Nat.cast_one,mul_zero,mul_one,sub_zero]
        linarith
  · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hk with rfl|rfl
    · apply sourceRowTerm_norm_from_scalar_power p hp hg hc eta a rho x w z heta ha hρ j 1 1 0 m (7/2) <| -x.re+max (1-w.re) 0
      · have hs := nonprincipal_kzero_norm p hp hg hc 3 (j+6*m) <| by decide
        rw [pow_mul_sqrt _ hQ] at hs
        norm_num only [Nat.cast_ofNat] at hs
        convert hs.trans <| hrelax <| 7/2 using 1 ;
          simp only [sourceScalar,Nat.reduceMul,Nat.reduceAdd,Nat.reduceEqDiff,ite_false,Nat.reduceSub]
      · norm_num only [Nat.cast_zero,Nat.cast_one,mul_zero,mul_one,sub_zero]
        linarith
    · apply sourceRowTerm_norm_from_scalar_power p hp hg hc eta a rho x w z heta ha hρ j 1 1 1 m 4 <| -x.re+max (1-w.re) 0
      · have hs := nonprincipal_kone_norm p hp hg hc 3 (j+6*m) (by decide) <| by decide
        simpa only [Nat.reduceMul,Nat.reduceAdd,hz0 4 1 <| by decide,Nat.reduceSub,Real.rpow_natCast,Real.rpow_ofNat] using
          hs.trans <| show Q^4≤2*Q^4 by nlinarith [pow_nonneg hQ.le 4]
      · norm_num only [Nat.cast_zero,Nat.cast_one,mul_zero,mul_one,sub_zero]
        linarith

end

section
variable (hQ : (4:ℝ)≤Ideal.absNorm ⟮p⟯) (heta : ‖eta‖≤1) (ha : ‖a‖≤1) (hρ : rho^6=1)
  (hx : (7/8:ℝ)≤x.re) (hw : (1/2:ℝ)≤w.re) (hz : (17/50:ℝ)≤z.re)
include hQ heta ha hρ hx hw hz

include hc in
lemma rowBaseFinite_selected_bound (j e l : ℕ) (hj : j<6)
    (hf : e=0 ∧ l=2 ∨ e=1 ∧ l=0 ∨ e=0 ∧ l=1 ∨ e=1 ∧ l=1) :
    ‖rowBaseFinite p hp hg eta a ((Ideal.absNorm ⟮p⟯:ℂ)^(-x))
      ((Ideal.absNorm ⟮p⟯:ℂ)^(-w)) (coordV (Ideal.absNorm ⟮p⟯) z)
      rho j e l‖≤16*𝒩 ⟮p⟯^(-x.re+max (1-w.re) 0) := by
  have hv := ProbeLocal.inv_one_sub_norm_le_two _ <| first_region_V_half _ hQ z hz
  have ht' (k : Fin 2) (m : ℕ) :
      ‖rowMarkedTerm p hp hg eta a ((Ideal.absNorm ⟮p⟯:ℂ)^(-x))
        ((Ideal.absNorm ⟮p⟯:ℂ)^(-w)) (coordV (Ideal.absNorm ⟮p⟯) z)
        rho j e l k.val m‖≤2*𝒩 ⟮p⟯^(-x.re+max (1-w.re) 0) := by
    rw [←sourceRowTerm_pos p hp hg eta a rho x w z j e l k.val m <| by rcases hf with h|h|h|h <;> omega]
    exact sourceRowTerm_selected_base p hp hg hc eta a rho x w z heta ha hρ hx hw hz
      j e l k.val m hj (by omega) hf
  unfold rowBaseFinite
  apply norm_sum_le _ _ |>.trans
  calc
    _ ≤ ∑ _k : Fin 2,8*𝒩 ⟮p⟯^(-x.re+max (1-w.re) 0) := by
      apply Finset.sum_le_sum
      intro k hk
      apply norm_add_le _ _ |>.trans
      have hab := norm_add_le _ _ |>.trans <| add_le_add (ht' k 0) <| ht' k 1
      have hd : ‖rowMarkedTerm p hp hg eta a ((Ideal.absNorm ⟮p⟯:ℂ)^(-x))
          ((Ideal.absNorm ⟮p⟯:ℂ)^(-w)) (coordV (Ideal.absNorm ⟮p⟯) z)
          rho j e l k.val 2/(1-coordV (Ideal.absNorm ⟮p⟯) z)‖≤4*𝒩 ⟮p⟯^(-x.re+max (1-w.re) 0) := by
        rw [div_eq_mul_inv,norm_mul]
        exact mul_le_mul (ht' k 2) hv (norm_nonneg _) (by positivity) |>.trans_eq <| by ring
      linarith
    _ = _ := by simp;ring

include hc in
theorem rowClosedMarked_selected_bound (j : ℕ) (hj : j<6) :
    ‖rowClosedMarked p hp hg eta a ((Ideal.absNorm ⟮p⟯:ℂ)^(-x))
      ((Ideal.absNorm ⟮p⟯:ℂ)^(-w)) (coordV (Ideal.absNorm ⟮p⟯) z) rho j‖≤128*𝒩 ⟮p⟯^(-x.re+max (1-w.re) 0) := by
  have hpow : 0≤𝒩 ⟮p⟯^(-x.re+max (1-w.re) 0) := by positivity
  have h02 := rowBaseFinite_selected_bound p hp hg hc eta a rho x w z hQ heta ha hρ hx hw hz j 0 2 hj <| by omega
  have h10 := rowBaseFinite_selected_bound p hp hg hc eta a rho x w z hQ heta ha hρ hx hw hz j 1 0 hj <| by omega
  have h01 := rowBaseFinite_selected_bound p hp hg hc eta a rho x w z hQ heta ha hρ hx hw hz j 0 1 hj <| by omega
  have h11 := rowBaseFinite_selected_bound p hp hg hc eta a rho x w z hQ heta ha hρ hx hw hz j 1 1 hj <| by omega
  have hr := ProbeLocal.inv_one_sub_norm_le_two _ <| first_region_R_half _ hQ a x z ha (by linarith) hz
  simp only [Complex.ofReal_natCast] at hr
  unfold rowClosedMarked
  rw [div_eq_mul_inv,norm_mul]
  apply mul_le_mul_of_nonneg_right
    (norm_add_le _ _ |>.trans <| add_le_add
      (norm_add_le _ _ |>.trans <| add_le_add
        (norm_add_le _ _ |>.trans <| add_le_add h02 h10) h01) h11) (norm_nonneg _) |>.trans
  nlinarith

end

def ramifiedSelected (j : ℕ) : ℂ :=
  star eta*(Ideal.absNorm ⟮p⟯:ℂ)^x*(1-coordV (Ideal.absNorm ⟮p⟯) z)*
    rowClosedMarked p hp hg eta a ((Ideal.absNorm ⟮p⟯:ℂ)^(-x))
      ((Ideal.absNorm ⟮p⟯:ℂ)^(-w)) (coordV (Ideal.absNorm ⟮p⟯) z) rho j -
    (Ideal.absNorm ⟮p⟯:ℂ)^(-w)*ramifiedClosed p hp hg eta a rho x w z j

lemma ramifiedSelected_eq_replacement (j : ℕ) :
    ramifiedSelected p hp hg eta a rho x w z j =
      ProbeLocal.compensatedReplacement (coordV (Ideal.absNorm ⟮p⟯) z) 0 0
        (rowClosedMarked p hp hg eta a ((Ideal.absNorm ⟮p⟯:ℂ)^(-x))
          ((Ideal.absNorm ⟮p⟯:ℂ)^(-w)) (coordV (Ideal.absNorm ⟮p⟯) z) rho j)
        (star eta*(Ideal.absNorm ⟮p⟯:ℂ)^x) ((Ideal.absNorm ⟮p⟯:ℂ)^(-w)) := by
  rw [ProbeLocal.continued_ramified_compensation]
  simp only [ramifiedSelected,ramifiedClosed,ProbeLocal.continuedCorrection,mul_zero,sub_zero,mul_one,div_one]

include hc in
theorem ramifiedSelected_bound (hQ : (4:ℝ)≤Ideal.absNorm ⟮p⟯)
    (heta : ‖eta‖≤1) (ha : ‖a‖≤1) (hρ : rho^6=1)
    (hx : (7/8:ℝ)≤x.re) (hw : (1/2:ℝ)≤w.re) (hz : (17/50:ℝ)≤z.re) (j : ℕ) (hj : j<6) :
    ‖ramifiedSelected p hp hg eta a rho x w z j‖≤385*𝒩 ⟮p⟯^max (1-w.re) 0 := by
  let Q : ℝ := Ideal.absNorm ⟮p⟯
  let B := max (1-w.re) 0
  have hQ0 : 0<Q := by dsimp [Q];linarith
  have hQ1 : 1≤Q := by dsimp [Q];linarith
  have hB0 : 0≤B := le_max_right _ _
  have hM := rowClosedMarked_selected_bound p hp hg hc eta a rho x w z hQ heta ha hρ hx hw hz j hj
  have hH := ramifiedClosed_first_region_bound p hp hg hc eta a rho x w z hQ heta ha hρ
    (by linarith) (by linarith) hz (by linarith) j hj
  have hV := first_region_V_half _ hQ z hz
  have h1V : ‖1-coordV (Ideal.absNorm ⟮p⟯) z‖≤3/2 := by
    have hh := norm_sub_le (1:ℂ) <| coordV (Ideal.absNorm ⟮p⟯) z
    simp only [norm_one] at hh
    linarith
  have hphase : ‖star eta*(Ideal.absNorm ⟮p⟯:ℂ)^x‖≤Q^x.re := by
    change ‖star eta*(Q:ℂ)^x‖≤Q^x.re
    rw [norm_mul,norm_star,Complex.norm_cpow_eq_rpow_re_of_pos hQ0]
    exact mul_le_of_le_one_left (Real.rpow_nonneg hQ0.le _) heta
  have hq : ‖(Ideal.absNorm ⟮p⟯:ℂ)^(-w)‖≤Q^B := by
    change ‖(Q:ℂ)^(-w)‖≤Q^B
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hQ0,Complex.neg_re]
    exact Real.rpow_le_rpow_of_exponent_le hQ1 <| by linarith
  have he : Q^x.re*Q^(-x.re+B)=Q^B := by rw [←Real.rpow_add hQ0];congr 1;ring
  unfold ramifiedSelected
  apply norm_sub_le _ _ |>.trans
  simp only [norm_mul] at hphase ⊢
  calc
    _ ≤ Q^x.re*(3/2)*(128*Q^(-x.re+B))+Q^B*193 := by
      gcongr
    _ = _ := by nlinarith [he]

end OAI.SevenEighths.ProbeEuler
