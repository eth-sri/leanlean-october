module

public import OAI.NumberTheory.DirichletL.Detector.HighRowsCentralStrictSelected
public import OAI.NumberTheory.DirichletL.Detector.HighRowsCentralLower

public section

namespace OAI.SevenEighths.ProbeEuler

open ConcretePrimeRowBridge

local notation "O" => ActualEisensteinCubic.O

lemma norm_div_le_twice (A H : ℂ) (hH : 1/2≤‖H‖) : ‖A/H‖≤2*‖A‖ := by
  rw [norm_div]
  apply (div_le_iff₀ (by linarith)).mpr
  nlinarith [norm_nonneg A]

variable (p : O) (hp : Prime p) [(Ideal.span {p}:Ideal O).IsMaximal]
  (hg : goodLambda∉Ideal.span {p}) (hc : ringChar (O ⧸ Ideal.span {p})≠2)

include hc in
theorem ramifiedSelected_central_quotient (eta a rho x w z) (alpha eps : ℝ)
    (hQ : (4:ℝ)≤Ideal.absNorm (Ideal.span {p}))
    (hsmall : 198*(Ideal.absNorm (Ideal.span {p}):ℝ)^(-10*eps)≤1/2)
    (heta : ‖eta‖≤1) (ha : ‖a‖≤1) (hρ : rho^6=1)
    (halpha : 51/100 ≤alpha) (halpha1 : alpha≤1) (heps : 0<eps) (heps1 : eps≤1/1000)
    (hx : x.re=alpha+16*eps) (hw : w.re=1-alpha-6*eps) (hz : z.re=17/50)
    (j) (hj : j<6) :
    let Q : ℝ := Ideal.absNorm (Ideal.span {p})
    Q^(-1:ℝ)*‖ramifiedSelected p hp hg eta a rho x w z j /
      ramifiedClosed p hp hg eta a rho x w z j‖≤
      800*Q^(-(1/2:ℝ))+ if 2≤j then 12*Q^(-w.re) else 0 := by
  dsimp only
  let Q : ℝ := Ideal.absNorm (Ideal.span {p})
  have hQ0 : 0<Q := by positivity
  have hreg := show ‖ramifiedSelected p hp hg eta a rho x w z j-ramifiedStrictSelected p hp hg eta a rho x w z j‖≤ 385*(Ideal.absNorm (Ideal.span {p}):ℝ)^(1/2:ℝ) by
      let Q : ℝ := Ideal.absNorm (Ideal.span {p})
      have hQ0 : 0<Q := by positivity
      have hrem := rowClosedMarked_central_remainder p hp hg hc eta a rho x w z alpha eps hQ heta ha hρ
        halpha halpha1 heps heps1 hx hw hz j hj
      dsimp only at hrem
      simp only [Complex.ofReal_natCast] at hrem
      have hH := ramifiedClosed_first_region_bound p hp hg hc eta a rho x w z hQ heta ha hρ
        (by grind) (by grind) (by grind) (by grind) j hj
      have hV := first_region_V_half _ hQ z (by grind)
      have h1V : ‖1-coordV Q z‖≤3/2 := by
        have h := norm_sub_le 1 (coordV Q z)
        rw [norm_one] at h
        grind
      have hphase : ‖star eta*(Ideal.absNorm (Ideal.span {p}):ℂ)^x‖≤Q^x.re := by
        rw [norm_mul,norm_star,←Complex.ofReal_natCast,Complex.norm_cpow_eq_rpow_re_of_pos hQ0]
        exact mul_le_of_le_one_left (Real.rpow_nonneg hQ0.le _) heta
      have hqw : ‖(Ideal.absNorm (Ideal.span {p}):ℂ)^(-w)‖≤Q^(1/2:ℝ) := by
        rw [←Complex.ofReal_natCast,Complex.norm_cpow_eq_rpow_re_of_pos hQ0,Complex.neg_re]
        exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by grind)
      have hid (B V M T q H : ℂ) : B*V*M-q*H-B*V*T=B*V*(M-T)-q*H := by ring
      unfold ramifiedSelected ramifiedStrictSelected
      rw [hid]
      apply (norm_sub_le _ _).trans
      simp only [norm_mul] at hphase ⊢
      calc
        _≤ Q^x.re*(3/2) *(128*Q^(1/2-x.re))+Q^(1/2:ℝ)*193 := by
          gcongr
        _=385*Q^(1/2:ℝ) := by
          have ht : Q^x.re*Q^(1/2-x.re)=Q^(1/2:ℝ) := by rw [←Real.rpow_add hQ0];simp
          nlinarith
  have hnorm := norm_div_le_twice (ramifiedSelected p hp hg eta a rho x w z j)
    _ (ramifiedClosed_central_lower p hp hg hc eta a rho x w z alpha eps hQ hsmall heta ha hρ
          halpha halpha1 heps heps1 hx hw hz j hj)
  have htri := (norm_add_le _ _).trans (add_le_add hreg (le_refl ‖ramifiedStrictSelected p hp hg eta a rho x w z j‖))
  rw [sub_add_cancel] at htri
  have hpow : Q^(-1:ℝ)*Q^(1/2:ℝ)=Q^(-(1/2:ℝ)) := by rw [←Real.rpow_add hQ0];norm_num
  have hqi : 0≤Q^(-1:ℝ) := Real.rpow_nonneg hQ0.le _
  by_cases hj2 : 2≤j
  · rw [ite_eq_left hj2]
    have hs := show ‖ramifiedStrictSelected p hp hg eta a rho x w z j‖≤ 6*(Ideal.absNorm (Ideal.span {p}):ℝ)^(1-w.re) by
        have hb := ramifiedStrictSelected_from_entry p hp hg eta a rho x w z j (1-x.re-w.re)
          hQ heta ha (by grind) (by grind) (sourceRowTerm_central_strict_norm p hp hg hc eta a rho x w z heta ha hρ j hj)
        grind
    have hprod : Q^(-1:ℝ)*Q^(1-w.re)=Q^(-w.re) := by rw [←Real.rpow_add hQ0];ring
    calc
      _≤Q^(-1:ℝ)*(2*(385*Q^(1/2:ℝ)+6*Q^(1-w.re))) := mul_le_mul_of_nonneg_left (hnorm.trans (by linarith)) hqi
      _=770*Q^(-(1/2:ℝ))+12*Q^(-w.re) := by grind
      _≤_ := by nlinarith [Real.rpow_nonneg hQ0.le (-(1/2))]
  · rw [ite_eq_right hj2,add_zero]
    have hs := show ‖ramifiedStrictSelected p hp hg eta a rho x w z j‖≤ 6*(Ideal.absNorm (Ideal.span {p}):ℝ)^(-w.re) by
        have hb := ramifiedStrictSelected_from_entry p hp hg eta a rho x w z j (-x.re-w.re)
          hQ heta ha (by grind) (by grind) (by
              apply sourceRowTerm_norm_from_scalar_power p hp hg hc eta a rho x w z heta ha hρ
                j 1 0 1 0 (1/2) (-x.re-w.re)
              · have hb := show ‖OAI.SevenEighths.ProbePrimePower.positiveScalar p hp.ne_zero (OAI.CompletedGauss.actualSextic (Ideal.span {p}) hg) 0 1 j‖≤ Real.sqrt (Ideal.absNorm (Ideal.span {p}):ℝ) by
                  have he := OAI.SevenEighths.ProbePrimePower.row_squarefree_kone p hp hg hc 0 0 j (by omega)
                  norm_num only [Nat.mul_zero,zero_add,mul_zero,add_zero,pow_zero,one_mul] at he
                  rw [he,ite_eq_right (by omega)]
                  split_ifs
                  · rw [norm_mul,norm_mul,norm_inv,
                      Complex.norm_eq_one_of_pow_eq_one (OAI.SevenEighths.ProbePrimePower.actualSextic_neg_one_sq _ hg) (by decide),
                      inv_one,one_mul,OAI.SevenEighths.ProbePrimePower.primeGauss_actual_norm p hp.ne_zero hg hc]
                    norm_num
                  · simp only [mul_zero,norm_zero]
                    positivity
                rw [Real.sqrt_eq_rpow] at hb
                have ht : 0≤(Ideal.absNorm (Ideal.span {p}):ℝ)^(1/2:ℝ) := by positivity
                simpa only [sourceScalar,Nat.reduceMul,Nat.reduceAdd,Nat.reduceSub,ite_false,
                  Nat.reduceEqDiff,mul_zero,add_zero] using hb.trans (show _≤2*(Ideal.absNorm (Ideal.span {p}):ℝ)^(1/2:ℝ) by linarith)
              · norm_num)
        grind
    have hqw : Q^(-w.re)≤Q^(1/2:ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by grind)
    calc
      _≤Q^(-1:ℝ)*(2*(391*Q^(1/2:ℝ))) := mul_le_mul_of_nonneg_left (hnorm.trans (by linarith)) hqi
      _=782*Q^(-(1/2:ℝ)) := by grind
      _≤_ := mul_le_mul_of_nonneg_right (by norm_num) (Real.rpow_nonneg hQ0.le _)
