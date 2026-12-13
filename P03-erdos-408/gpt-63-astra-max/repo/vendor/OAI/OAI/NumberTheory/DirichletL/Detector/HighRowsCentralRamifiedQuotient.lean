module

public import OAI.NumberTheory.DirichletL.Detector.HighRowsCentralEntry

@[expose] public noncomputable section

namespace OAI.SevenEighths.ProbeEuler

section
open scoped Classical
open ActualEisensteinCubic CompletedGauss ConcretePrimeRowBridge ProbePrimePower
variable (p : Eis) (hp : Prime p) [(⟮p⟯:EisIdeal).IsMaximal]
  (hg : goodLambda∉⟮p⟯) (hc : ringChar (Eis ⧸ ⟮p⟯)≠2)

variable (eta a rho x w z : ℂ)

section
variable (alpha eps : ℝ)

include hc in
theorem sourceRowTerm_central_nonstrict
    (heta : ‖eta‖≤1) (ha : ‖a‖≤1) (hρ : rho^6=1)
    (halpha : (51/100:ℝ)≤alpha) (halpha1 : alpha≤1) (heps : 0<eps) (heps1 : eps≤1/1000)
    (hx : x.re=alpha+16*eps) (hw : w.re=1-alpha-6*eps) (hz : z.re=17/50)
    (j e l k m : ℕ) (hj : j<6) (hk : k≤1)
    (hf : e=0 ∧ l=2 ∨ e=1 ∧ l=0 ∨ e=0 ∧ l=1 ∨ e=1 ∧ l=1)
    (hstrict : ¬(e=1 ∧ l=0 ∧ k=1 ∧ m=0)) :
    ‖sourceRowTerm p hp hg eta a rho x w z j e l k m‖≤2*𝒩 ⟮p⟯^(1/2-x.re) := by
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
      · apply sourceRowTerm_norm_from_scalar_power p hp hg hc eta a rho x w z heta ha hρ j 0 2 0 m 5 <| 1/2-x.re
        · have hs := even_base_kzero_norm p hp hg hc m j hj
          rw [ite_eq_left hm] at hs
          simpa only [Nat.reduceMul,Nat.reduceAdd,hz0 6 0 <| by decide,Nat.reduceSub,Real.rpow_natCast,Real.rpow_ofNat] using
            hs.trans <| show Q^5≤2*Q^5 by nlinarith [pow_nonneg hQ.le 5]
        linarith
      · apply sourceRowTerm_norm_from_scalar_power p hp hg hc eta a rho x w z heta ha hρ j 0 2 0 m 6 <| 1/2-x.re
        · have hs := even_base_kzero_norm p hp hg hc m j hj
          rw [ite_eq_right hm] at hs
          simpa only [Nat.reduceMul,Nat.reduceAdd,hz0 6 0 <| by decide,Nat.reduceSub,Real.rpow_natCast,Real.rpow_ofNat] using
            hs.trans <| show Q^6≤2*Q^6 by nlinarith [pow_nonneg hQ.le 6]
        grind
    · by_cases hm : m=0
      · subst m
        simp only [sourceRowTerm,sourceScalar,Nat.reduceMul,Nat.reduceAdd,Nat.reduceSub,
          Nat.reduceEqDiff,ite_false,mul_zero,add_zero,even_base_kone_zero p hp hg hc j hj,
          sourceWeightedScalar,zero_mul,mul_zero,norm_zero]
        positivity
      · apply sourceRowTerm_norm_from_scalar_power p hp hg hc eta a rho x w z heta ha hρ j 0 2 1 m 6 <| 1/2-x.re
        · simpa only [Nat.reduceMul,Nat.reduceAdd,hz0 6 1 <| by decide,Nat.reduceSub,Real.rpow_natCast,Real.rpow_ofNat] using
            nonprincipal_kone_norm p hp hg hc 5 (j+6*m) (by decide) (by decide) |>.trans <| show Q^6≤2*Q^6 by nlinarith [pow_nonneg hQ.le 6]
        grind
  · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hk with rfl|rfl
    · apply sourceRowTerm_norm_from_scalar_power p hp hg hc eta a rho x w z heta ha hρ j 1 0 0 m (1/2) <| 1/2-x.re
      · have hs := nonprincipal_kzero_norm p hp hg hc 0 (j+6*m) <| by decide
        simp only [pow_zero,one_mul,Real.sqrt_eq_rpow] at hs
        exact hs.trans <| hrelax <| 1/2
      linarith
    · have hm : m≠0 := fun hm => hstrict ⟨rfl,rfl,rfl,hm⟩
      apply sourceRowTerm_norm_from_scalar_power p hp hg hc eta a rho x w z heta ha hρ j 1 0 1 m (3/2) <| 1/2-x.re
      · have hs := positiveScalar_norm_le p hp hg hc 0 1 (j+6*m) <| by decide
        simp only [Nat.zero_add,pow_one] at hs
        have he : 2*Q*Real.sqrt Q=2*Q ^ᵣ (3/2) := by
          have ht := pow_mul_sqrt Q hQ 1
          norm_num at ht
          rw [mul_assoc,ht]
        grind
      grind
  · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hk with rfl|rfl
    · apply sourceRowTerm_norm_from_scalar_power p hp hg hc eta a rho x w z heta ha hρ j 0 1 0 m (5/2) <| 1/2-x.re
      · have hs := nonprincipal_kzero_norm p hp hg hc 2 (j+6*m) <| by decide
        rw [pow_mul_sqrt _ hQ] at hs
        norm_num only [Nat.cast_ofNat] at hs
        grind
      linarith
    · apply sourceRowTerm_norm_from_scalar_power p hp hg hc eta a rho x w z heta ha hρ j 0 1 1 m 3 <| 1/2-x.re
      · simpa only [Nat.reduceMul,Nat.reduceAdd,hz0 3 1 <| by decide,Nat.reduceSub,Real.rpow_natCast,Real.rpow_ofNat] using
          nonprincipal_kone_norm p hp hg hc 2 (j+6*m) (by decide) (by decide) |>.trans <| show Q^3≤2*Q^3 by nlinarith [pow_nonneg hQ.le 3]
      linarith
  · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hk with rfl|rfl
    · apply sourceRowTerm_norm_from_scalar_power p hp hg hc eta a rho x w z heta ha hρ j 1 1 0 m (7/2) <| 1/2-x.re
      · have hs := nonprincipal_kzero_norm p hp hg hc 3 (j+6*m) <| by decide
        rw [pow_mul_sqrt _ hQ] at hs
        norm_num only [Nat.cast_ofNat] at hs
        grind
      linarith
    · apply sourceRowTerm_norm_from_scalar_power p hp hg hc eta a rho x w z heta ha hρ j 1 1 1 m 4 <| 1/2-x.re
      · simpa only [Nat.reduceMul,Nat.reduceAdd,hz0 4 1 <| by decide,Nat.reduceSub,Real.rpow_natCast,Real.rpow_ofNat] using
          nonprincipal_kone_norm p hp hg hc 3 (j+6*m) (by decide) (by decide) |>.trans <| show Q^4≤2*Q^4 by nlinarith [pow_nonneg hQ.le 4]
      linarith

variable (hQ : (4:ℝ)≤Ideal.absNorm ⟮p⟯) (heta : ‖eta‖≤1) (ha : ‖a‖≤1) (hρ : rho^6=1)
  (halpha : (51/100:ℝ)≤alpha) (halpha1 : alpha≤1) (heps : 0<eps) (heps1 : eps≤1/1000)
  (hx : x.re=alpha+16*eps) (hw : w.re=1-alpha-6*eps) (hz : z.re=17/50)
include hQ heta ha hρ halpha halpha1 heps heps1 hx hw hz

include hc in
lemma rowBaseFinite_central_remainder (j e l : ℕ) (hj : j<6)
    (hf : e=0 ∧ l=2 ∨ e=1 ∧ l=0 ∨ e=0 ∧ l=1 ∨ e=1 ∧ l=1) :
    let Q : ℝ := Ideal.absNorm ⟮p⟯
    let T := rowMarkedTerm p hp hg eta a ((Q:ℂ)^(-x)) ((Q:ℂ)^(-w)) (coordV Q z) rho j e l
    ‖rowBaseFinite p hp hg eta a ((Q:ℂ)^(-x)) ((Q:ℂ)^(-w)) (coordV Q z) rho j e l-
      (if e=1 ∧ l=0 then T 1 0 else 0)‖≤16*Q^(1/2-x.re) := by
  dsimp only
  let Q : ℝ := Ideal.absNorm ⟮p⟯
  let T := rowMarkedTerm p hp hg eta a ((Q:ℂ)^(-x)) ((Q:ℂ)^(-w)) (coordV Q z) rho j e l
  have hpow : 0≤Q^(1/2-x.re) := by positivity
  have hv := ProbeLocal.inv_one_sub_norm_le_two _ <| first_region_V_half _ hQ z <| by rw [hz]
  have ht (k m : ℕ) (hk : k≤1) (hstrict : ¬(e=1 ∧ l=0 ∧ k=1 ∧ m=0)) :
      ‖T k m‖≤2*Q^(1/2-x.re) := by
    have ht0 : e+3*l≠0 := by rcases hf with h|h|h|h <;> omega
    dsimp only [T,Q]
    simp only [Complex.ofReal_natCast]
    rw [←sourceRowTerm_pos p hp hg eta a rho x w z j e l k m ht0]
    exact sourceRowTerm_central_nonstrict p hp hg hc eta a rho x w z alpha eps
      heta ha hρ halpha halpha1 heps heps1 hx hw hz j e l k m hj hk hf hstrict
  have hd (k : ℕ) (hk : k≤1) : ‖T k 2/(1-coordV Q z)‖≤4*Q^(1/2-x.re) := by
    rw [div_eq_mul_inv,norm_mul]
    exact mul_le_mul (ht k 2 hk <| by omega) hv (norm_nonneg _) (by positivity) |>.trans_eq <| by ring
  by_cases hb : e=1 ∧ l=0
  · rw [ite_eq_left hb]
    have hid : rowBaseFinite p hp hg eta a ((Q:ℂ)^(-x)) ((Q:ℂ)^(-w)) (coordV Q z) rho j e l-T 1 0=
        T 0 0+T 0 1+T 0 2/(1-coordV Q z)+T 1 1+T 1 2/(1-coordV Q z) := by
      simp only [rowBaseFinite,Fin.sum_univ_two]
      dsimp only [T]
      norm_num only [Fin.val_zero,Fin.val_one]
      ring
    change ‖rowBaseFinite p hp hg eta a ((Q:ℂ)^(-x)) ((Q:ℂ)^(-w)) (coordV Q z) rho j e l-T 1 0‖≤_
    rw [hid]
    have h00 := ht 0 0 (by omega) <| by omega
    have h01 := ht 0 1 (by omega) <| by omega
    have hn := norm_add_le _ _ |>.trans <| add_le_add
      (norm_add_le _ _ |>.trans <| add_le_add
        (norm_add_le _ _ |>.trans <| add_le_add (norm_add_le _ _ |>.trans <| add_le_add h00 h01) <| hd 0 <| by omega) <| ht 1 1 (by omega) <| by omega) <| hd 1 <| by omega
    exact hn.trans <| by linarith
  · rw [ite_eq_right hb,sub_zero]
    unfold rowBaseFinite
    apply norm_sum_le _ _ |>.trans
    calc
      _≤∑ _k : Fin 2,8*Q^(1/2-x.re) := by
        apply Finset.sum_le_sum
        intro k hk
        have h0 := ht k.val 0 (by omega) <| by tauto
        exact norm_add_le _ _ |>.trans (add_le_add (norm_add_le _ _ |>.trans <| add_le_add h0 <| ht k.val 1 (by omega) <| by omega) <| hd k.val <| by omega) |>.trans_eq <| by ring
      _=16*Q^(1/2-x.re) := by simp;ring

variable (j : ℕ) (hj : j<6)
include hj

include hc in
theorem rowClosedMarked_central_remainder :
    let Q : ℝ := Ideal.absNorm ⟮p⟯
    let R := evenRatio Q a ((Q:ℂ)^(-x)) <| coordV Q z
    let T := rowMarkedTerm p hp hg eta a ((Q:ℂ)^(-x)) ((Q:ℂ)^(-w)) (coordV Q z) rho j 1 0 1 0
    ‖rowClosedMarked p hp hg eta a ((Q:ℂ)^(-x)) ((Q:ℂ)^(-w)) (coordV Q z) rho j-T/(1-R)‖≤
      128*Q^(1/2-x.re) := by
  dsimp only
  have h02 := rowBaseFinite_central_remainder p hp hg hc eta a rho x w z alpha eps hQ heta ha hρ halpha halpha1 heps heps1 hx hw hz j 0 2 hj <| by omega
  have h10 := rowBaseFinite_central_remainder p hp hg hc eta a rho x w z alpha eps hQ heta ha hρ halpha halpha1 heps heps1 hx hw hz j 1 0 hj <| by omega
  have h01 := rowBaseFinite_central_remainder p hp hg hc eta a rho x w z alpha eps hQ heta ha hρ halpha halpha1 heps heps1 hx hw hz j 0 1 hj <| by omega
  have h11 := rowBaseFinite_central_remainder p hp hg hc eta a rho x w z alpha eps hQ heta ha hρ halpha halpha1 heps heps1 hx hw hz j 1 1 hj <| by omega
  dsimp only at h02 h10 h01 h11
  norm_num only [and_true,true_and,and_false,false_and,Nat.reduceEqDiff,ite_true,ite_false,sub_zero] at h02 h10 h01 h11
  have hr := ProbeLocal.inv_one_sub_norm_le_two _ <| first_region_R_half _ hQ a x z ha (by linarith) <| by rw [hz]
  simp only [Complex.ofReal_natCast] at *
  unfold rowClosedMarked
  rw [←sub_div,div_eq_mul_inv,norm_mul]
  have heq (A B C D T : ℂ) : A+B+C+D-T=A+(B-T)+C+D := by ring
  rw [heq]
  apply mul_le_mul_of_nonneg_right (norm_add_le _ _ |>.trans <| add_le_add
    (norm_add_le _ _ |>.trans <| add_le_add (norm_add_le _ _ |>.trans <| add_le_add h02 h10) h01) h11) (norm_nonneg _) |>.trans
  exact le_of_le_of_eq (mul_le_mul_of_nonneg_left hr <| by positivity) <| by ring

include hc in
lemma rowClosedMarked_central_size :
    ‖rowClosedMarked p hp hg eta a ((Ideal.absNorm ⟮p⟯:ℂ)^(-x))
      ((Ideal.absNorm ⟮p⟯:ℂ)^(-w)) (coordV (Ideal.absNorm ⟮p⟯) z) rho j‖≤
      132*𝒩 ⟮p⟯^(-10*eps) := by
  let Q : ℝ := Ideal.absNorm ⟮p⟯
  have hQ1 : 1≤Q := by dsimp [Q];linarith
  have hrem := rowClosedMarked_central_remainder p hp hg hc eta a rho x w z alpha eps hQ heta ha hρ
    halpha halpha1 heps heps1 hx hw hz j hj
  dsimp only at hrem
  simp only [Complex.ofReal_natCast] at hrem
  have ht := sourceRowTerm_central_strict_norm p hp hg hc eta a rho x w z heta ha hρ j hj
  rw [sourceRowTerm_pos p hp hg eta a rho x w z j 1 0 1 0 <| by omega] at ht
  have hr := ProbeLocal.inv_one_sub_norm_le_two _ <| first_region_R_half _ hQ a x z ha (by linarith) <| by rw [hz]
  have he : Q^(1-x.re-w.re)=Q^(-10*eps) := by congr 1;rw [hx,hw];ring
  have hn : Q^(1/2-x.re)≤Q^(-10*eps) := Real.rpow_le_rpow_of_exponent_le hQ1 <| by linarith
  have hdiv : ‖rowMarkedTerm p hp hg eta a ((Ideal.absNorm ⟮p⟯:ℂ)^(-x))
      ((Ideal.absNorm ⟮p⟯:ℂ)^(-w)) (coordV Q z) rho j 1 0 1 0 /
      (1-evenRatio (Ideal.absNorm ⟮p⟯) a ((Ideal.absNorm ⟮p⟯:ℂ)^(-x)) (coordV Q z))‖≤4*Q^(-10*eps) := by
    rw [div_eq_mul_inv,norm_mul]
    exact mul_le_mul ht hr (norm_nonneg _) (by positivity) |>.trans_eq <| by rw [he];ring
  dsimp only [Q] at hdiv
  have hh := norm_add_le _ _ |>.trans <| add_le_add hrem hdiv
  grind

include hc in
theorem ramifiedClosed_central_defect :
    ‖ramifiedClosed p hp hg eta a rho x w z j-1‖≤
      198*𝒩 ⟮p⟯^(-10*eps) := by
  have hb := rowClosedMarked_central_size p hp hg hc eta a rho x w z alpha eps hQ heta ha hρ
    halpha halpha1 heps heps1 hx hw hz j hj
  have hv := first_region_V_half _ hQ z <| by rw [hz]
  have hs := norm_sub_le (1:ℂ) <| coordV (Ideal.absNorm ⟮p⟯) z
  rw [norm_one] at hs
  unfold ramifiedClosed
  rw [add_sub_cancel_left,norm_mul]
  apply mul_le_mul (show ‖1-coordV (Ideal.absNorm ⟮p⟯) z‖≤3/2 by linarith)
    hb (norm_nonneg _) (by norm_num : (0:ℝ)≤3/2) |>.trans_eq
  ring

end

def ramifiedStrictSelected (j : ℕ) : ℂ :=
  star eta*(Ideal.absNorm ⟮p⟯:ℂ)^x*(1-coordV (Ideal.absNorm ⟮p⟯) z)*
    (rowMarkedTerm p hp hg eta a ((Ideal.absNorm ⟮p⟯:ℂ)^(-x))
      ((Ideal.absNorm ⟮p⟯:ℂ)^(-w)) (coordV (Ideal.absNorm ⟮p⟯) z) rho j 1 0 1 0 /
      (1-evenRatio (Ideal.absNorm ⟮p⟯) a ((Ideal.absNorm ⟮p⟯:ℂ)^(-x))
        (coordV (Ideal.absNorm ⟮p⟯) z)))

include hc in
theorem ramifiedSelected_central_regular (alpha eps : ℝ)
    (hQ : (4:ℝ)≤Ideal.absNorm ⟮p⟯)
    (heta : ‖eta‖≤1) (ha : ‖a‖≤1) (hρ : rho^6=1)
    (halpha : (51/100:ℝ)≤alpha) (halpha1 : alpha≤1) (heps : 0<eps) (heps1 : eps≤1/1000)
    (hx : x.re=alpha+16*eps) (hw : w.re=1-alpha-6*eps) (hz : z.re=17/50)
    (j : ℕ) (hj : j<6) :
    ‖ramifiedSelected p hp hg eta a rho x w z j-ramifiedStrictSelected p hp hg eta a rho x w z j‖≤
      385*𝒩 ⟮p⟯ ^ᵣ (1/2) := by
  let Q : ℝ := Ideal.absNorm ⟮p⟯
  have hQ0 : 0<Q := by dsimp [Q];linarith
  have hQ1 : 1≤Q := by linarith
  have hrem := rowClosedMarked_central_remainder p hp hg hc eta a rho x w z alpha eps hQ heta ha hρ
    halpha halpha1 heps heps1 hx hw hz j hj
  dsimp only at hrem
  simp only [Complex.ofReal_natCast] at hrem
  have hH := ramifiedClosed_first_region_bound p hp hg hc eta a rho x w z hQ heta ha hρ
    (by linarith) (by linarith) (by rw [hz]) (by linarith) j hj
  have hV := first_region_V_half _ hQ z <| by rw [hz]
  have h1V : ‖1-coordV Q z‖≤3/2 := by
    have h := norm_sub_le (1:ℂ) <| coordV Q z
    rw [norm_one] at h
    change ‖coordV Q z‖≤1/2 at hV
    linarith
  have hphase : ‖star eta*(Ideal.absNorm ⟮p⟯:ℂ)^x‖≤Q^x.re := by
    rw [norm_mul,norm_star,←Complex.ofReal_natCast,Complex.norm_cpow_eq_rpow_re_of_pos hQ0]
    exact mul_le_of_le_one_left (Real.rpow_nonneg hQ0.le _) heta
  have hqw : ‖(Ideal.absNorm ⟮p⟯:ℂ)^(-w)‖≤Q ^ᵣ (1/2) := by
    rw [←Complex.ofReal_natCast,Complex.norm_cpow_eq_rpow_re_of_pos hQ0,Complex.neg_re]
    exact Real.rpow_le_rpow_of_exponent_le hQ1 <| by linarith
  have hid (B V M T q H : ℂ) : B*V*M-q*H-B*V*T=B*V*(M-T)-q*H := by ring
  unfold ramifiedSelected ramifiedStrictSelected
  rw [hid]
  apply norm_sub_le _ _ |>.trans
  simp only [norm_mul] at hphase ⊢
  calc
    _≤Q^x.re*(3/2)*(128*Q^(1/2-x.re))+Q ^ᵣ (1/2)*193 := by
      gcongr
    _=_ := by
      have ht : Q^x.re*Q^(1/2-x.re)=Q ^ᵣ (1/2) := by rw [←Real.rpow_add hQ0];congr 1;ring
      nlinarith [ht]

end

section
open scoped Topology
open Filter ActualEisensteinCubic ConcretePrimeRowBridge

theorem central_correction_threshold (eps : ℝ) (heps : 0<eps) :
    ∃Q0 : ℝ,480≤Q0 ∧ ∀Q : ℝ,Q0≤Q→198*Q^(-10*eps)≤1/2 := by
  have hh : Tendsto (fun Q : ℝ=>198*Q^(-10*eps)) atTop <| nhds 0 := by
    simpa only [mul_zero,neg_mul] using
      tendsto_rpow_neg_atTop (show 0<10*eps by positivity) |>.const_mul (198:ℝ)
  obtain ⟨Q0,hQ0⟩ := Filter.eventually_atTop.mp <| hh.eventually <| eventually_lt_nhds (by norm_num : (0:ℝ)<1/2)
  refine ⟨max 480 Q0,le_max_left _ _,?_⟩
  grind

variable (p : Eis) (hp : Prime p) [(⟮p⟯:EisIdeal).IsMaximal]
  (hg : goodLambda∉⟮p⟯) (hc : ringChar (Eis ⧸ ⟮p⟯)≠2)

include hc in
theorem ramifiedClosed_central_lower (eta a rho x w z : ℂ) (alpha eps : ℝ)
    (hQ : (4:ℝ)≤Ideal.absNorm ⟮p⟯)
    (hsmall : 198*𝒩 ⟮p⟯^(-10*eps)≤1/2)
    (heta : ‖eta‖≤1) (ha : ‖a‖≤1) (hρ : rho^6=1)
    (halpha : (51/100:ℝ)≤alpha) (halpha1 : alpha≤1) (heps : 0<eps) (heps1 : eps≤1/1000)
    (hx : x.re=alpha+16*eps) (hw : w.re=1-alpha-6*eps) (hz : z.re=17/50)
    (j : ℕ) (hj : j<6) :
    1/2≤‖ramifiedClosed p hp hg eta a rho x w z j‖ := by
  have hd := ramifiedClosed_central_defect p hp hg hc eta a rho x w z alpha eps hQ heta ha hρ
    halpha halpha1 heps heps1 hx hw hz j hj
  have hh := norm_add_le (1-ramifiedClosed p hp hg eta a rho x w z j)
    <| ramifiedClosed p hp hg eta a rho x w z j
  rw [sub_add_cancel,norm_one,norm_sub_rev] at hh
  linarith

end

section
open ActualEisensteinCubic ConcretePrimeRowBridge
variable (p : Eis) (hp : Prime p) [(⟮p⟯:EisIdeal).IsMaximal]
  (hg : goodLambda∉⟮p⟯) (hc : ringChar (Eis ⧸ ⟮p⟯)≠2)

variable (eta a rho x w z : ℂ)

lemma ramifiedStrictSelected_from_entry (j : ℕ) (b : ℝ)
    (hQ : (4:ℝ)≤Ideal.absNorm ⟮p⟯) (heta : ‖eta‖≤1) (ha : ‖a‖≤1)
    (hx : (51/100:ℝ)≤x.re) (hz : (17/50:ℝ)≤z.re)
    (ht : ‖sourceRowTerm p hp hg eta a rho x w z j 1 0 1 0‖≤
      2*𝒩 ⟮p⟯^b) :
    ‖ramifiedStrictSelected p hp hg eta a rho x w z j‖≤
      6*𝒩 ⟮p⟯^(x.re+b) := by
  let Q : ℝ := Ideal.absNorm ⟮p⟯
  have hQ0 : 0<Q := by dsimp [Q];linarith
  rw [sourceRowTerm_pos p hp hg eta a rho x w z j 1 0 1 0 <| by omega] at ht
  have hr := ProbeLocal.inv_one_sub_norm_le_two _ <| first_region_R_half _ hQ a x z ha hx hz
  simp only [Complex.ofReal_natCast] at hr
  have hv := first_region_V_half _ hQ z hz
  have hs := norm_sub_le (1:ℂ) <| coordV Q z
  rw [norm_one] at hs
  have h1V : ‖1-coordV Q z‖≤3/2 := by change ‖coordV Q z‖≤1/2 at hv;linarith
  have hphase : ‖star eta*(Ideal.absNorm ⟮p⟯:ℂ)^x‖≤Q^x.re := by
    rw [norm_mul,norm_star,←Complex.ofReal_natCast,Complex.norm_cpow_eq_rpow_re_of_pos hQ0]
    exact mul_le_of_le_one_left (Real.rpow_nonneg hQ0.le _) heta
  unfold ramifiedStrictSelected
  rw [div_eq_mul_inv]
  simp only [norm_mul] at hphase ⊢
  calc
    _≤Q^x.re*(3/2)*(2*Q^b*2) := by gcongr
    _=_ := by rw [Real.rpow_add hQ0];ring

variable (hQ : (4:ℝ)≤Ideal.absNorm ⟮p⟯) (heta : ‖eta‖≤1) (ha : ‖a‖≤1) (hρ : rho^6=1)
  (hx : (51/100:ℝ)≤x.re) (hz : (17/50:ℝ)≤z.re) (j : ℕ)
include hQ heta ha hρ hx hz

include hc in
theorem ramifiedStrictSelected_central_norm (hj : j<6) :
    ‖ramifiedStrictSelected p hp hg eta a rho x w z j‖≤
      6*𝒩 ⟮p⟯^(1-w.re) := by
  convert (ramifiedStrictSelected_from_entry p hp hg eta a rho x w z j (1-x.re-w.re)
    hQ heta ha hx hz <| sourceRowTerm_central_strict_norm p hp hg hc eta a rho x w z heta ha hρ j hj) using 1 ; congr 2 ; ring

include hc in
theorem ramifiedStrictSelected_boundary_norm (hj : j≤1) :
    ‖ramifiedStrictSelected p hp hg eta a rho x w z j‖≤
      6*𝒩 ⟮p⟯^(-w.re) := by
  convert (ramifiedStrictSelected_from_entry p hp hg eta a rho x w z j (-x.re-w.re)
    hQ heta ha hx hz <| sourceRowTerm_central_boundary_norm p hp hg hc eta a rho x w z heta ha hρ j hj) using 1 ; congr 2 ; ring

end
open ActualEisensteinCubic ConcretePrimeRowBridge

lemma norm_div_le_twice (A H : ℂ) (hH : 1/2≤‖H‖) : ‖A/H‖≤2*‖A‖ := by
  rw [norm_div]
  apply div_le_iff₀ (by linarith : 0<‖H‖) |>.mpr
  nlinarith [norm_nonneg A]

variable (p : Eis) (hp : Prime p) [(⟮p⟯:EisIdeal).IsMaximal]
  (hg : goodLambda∉⟮p⟯) (hc : ringChar (Eis ⧸ ⟮p⟯)≠2)

include hc in
theorem ramifiedSelected_central_quotient (eta a rho x w z : ℂ) (alpha eps : ℝ)
    (hQ : (4:ℝ)≤Ideal.absNorm ⟮p⟯)
    (hsmall : 198*𝒩 ⟮p⟯^(-10*eps)≤1/2)
    (heta : ‖eta‖≤1) (ha : ‖a‖≤1) (hρ : rho^6=1)
    (halpha : (51/100:ℝ)≤alpha) (halpha1 : alpha≤1) (heps : 0<eps) (heps1 : eps≤1/1000)
    (hx : x.re=alpha+16*eps) (hw : w.re=1-alpha-6*eps) (hz : z.re=17/50)
    (j : ℕ) (hj : j<6) :
    let Q : ℝ := Ideal.absNorm ⟮p⟯
    Q ^ᵣ (-1)*‖ramifiedSelected p hp hg eta a rho x w z j /
      ramifiedClosed p hp hg eta a rho x w z j‖≤
      800*Q^(-(1/2:ℝ))+(if 2≤j then 12*Q^(-w.re) else 0) := by
  dsimp only
  let Q : ℝ := Ideal.absNorm ⟮p⟯
  have hQ0 : 0<Q := by dsimp [Q];linarith
  have hQ1 : 1≤Q := by linarith
  have hH := ramifiedClosed_central_lower p hp hg hc eta a rho x w z alpha eps hQ hsmall heta ha hρ
    halpha halpha1 heps heps1 hx hw hz j hj
  have hreg := ramifiedSelected_central_regular p hp hg hc eta a rho x w z alpha eps hQ heta ha hρ
    halpha halpha1 heps heps1 hx hw hz j hj
  have hnorm := norm_div_le_twice (ramifiedSelected p hp hg eta a rho x w z j)
    (ramifiedClosed p hp hg eta a rho x w z j) hH
  have htri := norm_add_le _ _ |>.trans <| add_le_add hreg <| le_refl ‖ramifiedStrictSelected p hp hg eta a rho x w z j‖
  rw [sub_add_cancel] at htri
  have hpow : Q ^ᵣ (-1)*Q ^ᵣ (1/2)=Q^(-(1/2:ℝ)) := by rw [←Real.rpow_add hQ0];norm_num
  have hqi : 0≤Q ^ᵣ (-1) := Real.rpow_nonneg hQ0.le _
  by_cases hj2 : 2≤j
  · rw [ite_eq_left hj2]
    have hs := ramifiedStrictSelected_central_norm p hp hg hc eta a rho x w z hQ heta ha hρ
      (by rw [hx];linarith) (by rw [hz]) j hj
    have hb : ‖ramifiedSelected p hp hg eta a rho x w z j‖≤385*Q ^ᵣ (1/2)+6*Q^(1-w.re) := by linarith
    have hprod : Q ^ᵣ (-1)*Q^(1-w.re)=Q^(-w.re) := by rw [←Real.rpow_add hQ0];congr 1;ring
    calc
      _≤Q ^ᵣ (-1)*(2*(385*Q ^ᵣ (1/2)+6*Q^(1-w.re))) := mul_le_mul_of_nonneg_left (hnorm.trans <| by linarith) hqi
      _=770*Q^(-(1/2:ℝ))+12*Q^(-w.re) := by nlinarith [hpow,hprod]
      _≤_ := by nlinarith [Real.rpow_nonneg hQ0.le (-(1/2:ℝ))]
  · rw [ite_eq_right hj2,add_zero]
    have hs := ramifiedStrictSelected_boundary_norm p hp hg hc eta a rho x w z hQ heta ha hρ
      (by linarith) (by rw [hz]) j <| by omega
    have hqw : Q^(-w.re)≤Q ^ᵣ (1/2) := Real.rpow_le_rpow_of_exponent_le hQ1 <| by rw [hw];linarith
    calc
      _≤Q ^ᵣ (-1)*(2*(391*Q ^ᵣ (1/2))) := mul_le_mul_of_nonneg_left (hnorm.trans <| by linarith) hqi
      _=782*Q^(-(1/2:ℝ)) := by nlinarith [hpow]
      _≤_ := mul_le_mul_of_nonneg_right (by norm_num) <| Real.rpow_nonneg hQ0.le _

end OAI.SevenEighths.ProbeEuler
