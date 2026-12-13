module

public import OAI.NumberTheory.DirichletL.Detector.HighRowsSelectedUnramified
public import OAI.NumberTheory.DirichletL.Detector.HighRowsSelectedRamified

@[expose] public noncomputable section

namespace OAI.SevenEighths.ProbeEuler
open ProbeLocal

variable (Q a e : ℝ) (A eta v x w z : ℂ) (hQ : 4≤Q) (ha : (51/100:ℝ)≤a) (ha1 : a≤1) (he : 0<e)
  (he1 : e≤1/1000) (hA : ‖A‖≤1)
include hQ ha ha1 he he1 hA

lemma central_unramified_error_weights (heta : ‖eta‖≤1) (hv : ‖v‖≤1)
    (hx : x.re=a+16*e) (hw : w.re=1-a-6*e) (hz : z.re=17/50) :
    let L := Q^(6*e)
    let E := unramifiedMarked Q A eta v x w z+coordD Q eta v x
    L^2*‖coordV Q z‖≤Q^(-(51/100:ℝ)) ∧
    L^2*‖coordD Q eta v x‖≤Q^(-(51/100:ℝ)) ∧
    L^2*‖E‖≤28*Q^(-(51/100:ℝ)) ∧
    L*‖star eta*(Q:ℂ)^x‖*‖E‖≤28*Q^(-(51/100:ℝ)) := by
  dsimp only
  have hQ0 : 0<Q := by linarith
  have hQ1 : 1≤Q := by linarith
  let R := coordR Q A x z
  let V := coordV Q z
  let W := coordW Q v w
  let D := coordD Q eta v x
  let K := coordK Q eta x w
  let B := star eta*(Q:ℂ)^x
  let L := Q^(6*e)
  have hL : 1≤L := Real.one_le_rpow hQ1 <| by positivity
  have hL0 : 0≤L := by positivity
  have hR := coordR_norm_le Q hQ0 A x z hA
  have hV := coordV_norm Q hQ0 z
  have hD := coordD_norm_le Q hQ0 eta v x heta hv
  have hK := coordK_norm_le Q hQ1 eta x w heta
  have hW : ‖W‖≤L := coordW_norm_le Q hQ0 v w hv |>.trans
    <| Real.rpow_le_rpow_of_exponent_le hQ1 <| by linarith
  have hB : ‖B‖≤Q^x.re := by
    dsimp only [B]
    rw [norm_mul,norm_star,Complex.norm_cpow_eq_rpow_re_of_pos hQ0]
    exact mul_le_of_le_one_left (Real.rpow_nonneg hQ0.le _) heta
  have hRh := hR.trans <| rpow_le_half Q _ hQ <| by rw [hx,hz];linarith
  have hVh := hV.le.trans <| rpow_le_half Q _ hQ <| by rw [hz];norm_num
  have hDh := hD.trans <| rpow_le_half Q _ hQ <| by rw [hx];linarith
  have hE : ‖unramifiedMarked Q A eta v x w z+D‖≤24*L*‖R‖+4*‖K‖*‖V‖ := by
    have hh := unramified_marked_error_bound R V (Q:ℂ)⁻¹ K W D hRh hVh (by
      rw [norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hQ0,←one_div]
      exact div_le_one hQ0 |>.mpr hQ1) hDh
    apply hh.trans
    nlinarith [mul_le_mul_of_nonneg_left (show 1+‖W‖≤2*L by linarith) (norm_nonneg R)]
  have weighted (k r N : ℝ) (hN : N≤Q^r) (hexp : k+r≤-(51/100:ℝ)) :
      Q^k*N≤Q^(-(51/100:ℝ)) := le_trans (mul_le_mul_of_nonneg_left hN <| Real.rpow_nonneg hQ0.le _) <| le_of_eq_of_le (Real.rpow_add hQ0 _ _).symm <| Real.rpow_le_rpow_of_exponent_le hQ1 hexp
  have hLR : L^3*‖R‖≤Q^(-(51/100:ℝ)) := by
    dsimp [L]
    rw [←Real.rpow_mul_natCast hQ0.le]
    exact weighted _ _ _ hR <| by linarith
  have hLKV : L^2*(‖K‖*‖V‖)≤Q^(-(51/100:ℝ)) := by
    have hkv : ‖K‖*‖V‖≤Q^(1-x.re-w.re-6*z.re) := le_of_le_of_eq (mul_le_mul hK hV.le (norm_nonneg _) <| Real.rpow_nonneg hQ0.le _) <| by rw [←Real.rpow_add hQ0];congr 1;ring
    dsimp [L]
    rw [←Real.rpow_mul_natCast hQ0.le]
    exact weighted _ _ _ hkv <| by linarith
  have hLBR : L^2*(‖B‖*‖R‖)≤Q^(-(51/100:ℝ)) := by
    have hbr : ‖B‖*‖R‖≤Q^(4-5*x.re-6*z.re) := le_of_le_of_eq (mul_le_mul hB hR (norm_nonneg _) <| Real.rpow_nonneg hQ0.le _) <| by rw [←Real.rpow_add hQ0];congr 1;ring
    dsimp [L]
    rw [←Real.rpow_mul_natCast hQ0.le]
    exact weighted _ _ _ hbr <| by grind
  have hLBKV : L*(‖B‖*‖K‖*‖V‖)≤Q^(-(51/100:ℝ)) := by
    have hbkv : ‖B‖*‖K‖*‖V‖≤Q^(1-w.re-6*z.re) := by
      calc
        _ ≤ Q^x.re*Q^(1-x.re-w.re)*Q^(-6*z.re) := by
          gcongr
          exact hV.le
        _ = _ := by rw [←Real.rpow_add hQ0,←Real.rpow_add hQ0];congr 1;ring
    exact weighted _ _ _ hbkv <| by grind
  refine ⟨?_,?_,?_,?_⟩
  · change L^2*‖V‖≤_
    rw [←Real.rpow_mul_natCast hQ0.le]
    exact weighted _ _ _ hV.le <| by rw [hz];linarith
  · change L^2*‖D‖≤_
    rw [←Real.rpow_mul_natCast hQ0.le]
    exact weighted _ _ _ hD <| by rw [hx];linarith
  · have hh := mul_le_mul_of_nonneg_left hE <| sq_nonneg L
    grind
  · have hh := mul_le_mul_of_nonneg_left hE <| mul_nonneg hL0 <| norm_nonneg B
    grind

lemma unramifiedSelected_central_error (heta : ‖eta‖=1) (hv : ‖v‖=1)
    (hx : x.re=a+16*e) (hw : w.re=1-a-6*e) (hz : z.re=17/50) :
    ‖unramifiedSelected Q A eta v x w z+unramifiedClosed Q A eta v x w z*star v‖≤
      720*Q^(-(51/100:ℝ)) := by
  have hQ0 : 0<Q := by linarith
  have hQ1 : 1≤Q := by linarith
  have hV : ‖coordV Q z‖≤1/2 := by
    rw [coordV_norm Q hQ0]
    exact rpow_le_half Q _ hQ <| by rw [hz];norm_num
  have hD :=
    coordD_norm_le Q hQ0 eta v x heta.le hv.le |>.trans
      <| rpow_le_half Q _ hQ <| by rw [hx];linarith
  have hW : ‖coordW Q v w‖≤Q^(6*e) := coordW_norm_le Q hQ0 v w hv.le |>.trans
    <| Real.rpow_le_rpow_of_exponent_le hQ1 <| by linarith
  have hq : ‖(Q:ℂ)^(-w)‖≤Q^(6*e) := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hQ0,Complex.neg_re]
    exact Real.rpow_le_rpow_of_exponent_le hQ1 <| by linarith
  obtain ⟨hVT,hDT,hET,hBET⟩ := central_unramified_error_weights Q a e A eta v x w z
    hQ ha ha1 he he1 hA heta.le hv.le hx hw hz
  have hi := selected_phase_identities Q eta v x w hQ0 heta hv
  have hh := central_phase_error_bound (coordV Q z) (coordW Q v w) (coordD Q eta v x)
    (unramifiedMarked Q A eta v x w z) (star eta*(Q:ℂ)^x) ((Q:ℂ)^(-w)) (star v)
    (Q^(6*e)) (Q^(-(51/100:ℝ))) (Real.one_le_rpow hQ1 <| by positivity) hV hD hW hq (by rw [norm_star,hv])
    hVT hDT hET hBET hi.1 hi.2
  exact hh

end OAI.SevenEighths.ProbeEuler

namespace OAI.SevenEighths.ProbePrimePower
open ActualEisensteinCubic CompletedGauss ConcretePrimeRowBridge
variable (p : Eis) (hp : Prime p) [(⟮p⟯:EisIdeal).IsMaximal]
  (hg : goodLambda∉⟮p⟯) (hc : ringChar (Eis ⧸ ⟮p⟯)≠2)

include hc in
lemma squarefree_base_boundary_norm (j : ℕ) (hj : j≤1) :
    ‖positiveScalar p hp.ne_zero (actualSextic ⟮p⟯ hg) 0 1 j‖≤
      Real.sqrt 𝒩 ⟮p⟯ := by
  have he := row_squarefree_kone p hp hg hc 0 0 j <| by omega
  norm_num only [Nat.mul_zero,zero_add,mul_zero,add_zero,pow_zero,one_mul] at he
  rw [he,ite_eq_right <| by omega]
  split_ifs
  · rw [norm_mul,norm_mul,norm_inv,
      Complex.norm_eq_one_of_pow_eq_one (actualSextic_neg_one_sq _ hg) <| by decide,
      inv_one,one_mul,primeGauss_actual_norm p hp.ne_zero hg hc]
    norm_num
  · simp only [mul_zero,norm_zero]
    positivity

include hc in
lemma squarefree_base_strict_norm (j : ℕ) (hj : j<6) :
    ‖positiveScalar p hp.ne_zero (actualSextic ⟮p⟯ hg) 0 1 j‖≤
      𝒩 ⟮p⟯ ^ᵣ (3/2) := by
  have he := row_squarefree_kone p hp hg hc 0 0 j hj
  norm_num only [Nat.mul_zero,zero_add,mul_zero,add_zero,pow_zero,one_mul] at he
  have hQ : (0:ℝ)<Ideal.absNorm ⟮p⟯ := by
    exact_mod_cast Nat.pos_of_ne_zero <| Ideal.absNorm_eq_zero_iff.not.mpr
      <| Ideal.span_singleton_eq_bot.not.mpr hp.ne_zero
  have hQ1 : (1:ℝ)≤Ideal.absNorm ⟮p⟯ := by
    have hh := SmoothMobiusCorrection.prime_norm_two_le
      ⟨⟮p⟯,Ideal.prime_span_singleton_iff.mpr hp⟩
    change 2≤Ideal.absNorm ⟮p⟯ at hh
    exact_mod_cast (show 1≤Ideal.absNorm ⟮p⟯ by omega)
  have hfac : ‖if 1<j then (Ideal.absNorm ⟮p⟯:ℂ)-1 else if j=1 ∧ True then -(1:ℂ) else 0‖≤
      𝒩 ⟮p⟯ := by
    split_ifs
    · rw [←Complex.ofReal_natCast,←Complex.ofReal_one,←Complex.ofReal_sub,Complex.norm_real,
        Real.norm_eq_abs,abs_of_nonneg <| by linarith]
      linarith
    · simpa using hQ1
    · simp
  rw [he,norm_mul,norm_mul,norm_inv,
    Complex.norm_eq_one_of_pow_eq_one (actualSextic_neg_one_sq _ hg) <| by decide,
    inv_one,one_mul,primeGauss_actual_norm p hp.ne_zero hg hc]
  exact le_of_le_of_eq (mul_le_mul_of_nonneg_left hfac <| Real.sqrt_nonneg _) <| by
      rw [mul_comm]
      convert ProbeEuler.pow_mul_sqrt 𝒩 ⟮p⟯ hQ 1 using 1 <;> norm_num

end OAI.SevenEighths.ProbePrimePower

namespace OAI.SevenEighths.ProbeEuler

section

variable (Q a e : ℝ) (A eta v x w z : ℂ) (hQ : 480≤Q) (ha : (51/100:ℝ)≤a) (ha1 : a≤1) (he : 0<e)
  (he1 : e≤1/1000) (hA : ‖A‖≤1)
include hQ ha ha1 he he1 hA

lemma unramifiedClosed_central_lower (heta : ‖eta‖≤1) (hv : ‖v‖≤1)
    (hx : x.re=a+16*e) (hw : w.re=1-a-6*e) (hz : z.re=17/50) :
    1/2≤‖unramifiedClosed Q A eta v x w z‖ := by
  have hd := unramifiedClosed_first_region_bound Q A eta v x w z (10*e)
    (by linarith) hA heta hv (by positivity) (by linarith)
    (by rw [hz]) (by linarith) <| by linarith
  have hp : Q^(-1-min (10*e) (1/50:ℝ))≤Q ^ᵣ (-1) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) <| by
      have hm : 0≤min (10*e) (1/50:ℝ) := by positivity
      linarith
  have hi : Q ^ᵣ (-1)≤1/480 := by
    rw [Real.rpow_neg_one,←one_div]
    exact one_div_le_one_div_of_le (by norm_num) hQ
  have ht' := norm_add_le (1-unramifiedClosed Q A eta v x w z)
    <| unramifiedClosed Q A eta v x w z
  rw [sub_add_cancel,norm_one,norm_sub_rev] at ht'
  nlinarith

lemma unramifiedSelected_central_quotient (heta : ‖eta‖=1) (hv : ‖v‖=1)
    (hx : x.re=a+16*e) (hw : w.re=1-a-6*e) (hz : z.re=17/50) :
    ‖unramifiedSelected Q A eta v x w z/unramifiedClosed Q A eta v x w z+star v‖≤
      1440*Q^(-(51/100:ℝ)) := by
  have hh := unramifiedClosed_central_lower Q a e A eta v x w z hQ ha ha1 he he1 hA heta.le hv.le hx hw hz
  have hn : unramifiedClosed Q A eta v x w z≠0 := by
    intro hz;rw [hz,norm_zero] at hh;norm_num at hh
  have hp : 0<‖unramifiedClosed Q A eta v x w z‖ := by linarith
  have hb := unramifiedSelected_central_error Q a e A eta v x w z
    (by linarith) ha ha1 he he1 hA heta hv hx hw hz
  have hid : unramifiedSelected Q A eta v x w z/unramifiedClosed Q A eta v x w z+star v=
      (unramifiedSelected Q A eta v x w z+unramifiedClosed Q A eta v x w z*star v)/
      unramifiedClosed Q A eta v x w z := by field_simp
  rw [hid,norm_div]
  apply div_le_iff₀ hp |>.mpr
  have ht : 0≤Q^(-(51/100:ℝ)) := Real.rpow_nonneg (by linarith) _
  nlinarith

end
open ActualEisensteinCubic ConcretePrimeRowBridge ProbePrimePower
variable (p : Eis) (hp : Prime p) [(⟮p⟯:EisIdeal).IsMaximal]
  (hg : goodLambda∉⟮p⟯) (hc : ringChar (Eis ⧸ ⟮p⟯)≠2)

variable (eta a rho x w z : ℂ) (heta : ‖eta‖≤1) (ha : ‖a‖≤1) (hρ : rho^6=1) (j : ℕ)
include heta ha hρ

include hc in
lemma sourceRowTerm_central_strict_norm (hj : j<6) :
    ‖sourceRowTerm p hp hg eta a rho x w z j 1 0 1 0‖≤
      2*𝒩 ⟮p⟯^(1-x.re-w.re) := by
  apply sourceRowTerm_norm_from_scalar_power p hp hg hc eta a rho x w z heta ha hρ
    j 1 0 1 0 (3/2) <| 1-x.re-w.re
  · have hb := squarefree_base_strict_norm p hp hg hc j hj
    have ht : 0≤𝒩 ⟮p⟯ ^ᵣ (3/2) := by positivity
    simpa only [sourceScalar,Nat.reduceMul,Nat.reduceAdd,Nat.reduceSub,ite_false,
      Nat.reduceEqDiff,mul_zero,add_zero] using hb.trans <| show _≤2*𝒩 ⟮p⟯ ^ᵣ (3/2) by linarith
  · norm_num ; linarith

include hc in
lemma sourceRowTerm_central_boundary_norm (hj : j≤1) :
    ‖sourceRowTerm p hp hg eta a rho x w z j 1 0 1 0‖≤
      2*𝒩 ⟮p⟯^(-x.re-w.re) := by
  apply sourceRowTerm_norm_from_scalar_power p hp hg hc eta a rho x w z heta ha hρ
    j 1 0 1 0 (1/2) <| -x.re-w.re
  · have hb := squarefree_base_boundary_norm p hp hg hc j hj
    rw [Real.sqrt_eq_rpow] at hb
    have ht : 0≤𝒩 ⟮p⟯ ^ᵣ (1/2) := by positivity
    exact hb.trans <| show _≤2*𝒩 ⟮p⟯ ^ᵣ (1/2) by linarith
  · norm_num

end OAI.SevenEighths.ProbeEuler
