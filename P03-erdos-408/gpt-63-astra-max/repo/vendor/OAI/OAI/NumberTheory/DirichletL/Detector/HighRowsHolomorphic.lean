module

public import OAI.NumberTheory.DirichletL.Detector.HighRowsRegion
public import OAI.NumberTheory.DirichletL.Detector.GlobalHolomorphic

@[expose] public noncomputable section

namespace OAI.SevenEighths.ProbePrimePower
open scoped Classical
open ActualEisensteinCubic CompletedGauss ConcretePrimeRowBridge CubicEisenstein ConcreteTraceCRT

section
variable (p : Eis) (hp : p≠0)

lemma primeGauss_norm_le (χ : MulChar (Eis ⧸ ⟮p⟯) ℂ) (h : Eis) :
    ‖primeGauss p hp χ h‖≤𝒩 ⟮p⟯ := by
  let := finite_quotient_span hp
  let : Fintype <| Eis ⧸ ⟮p⟯ := Fintype.ofFinite _
  rw [primeGauss,tsum_fintype]
  calc
    _ ≤ ∑ _x : Eis ⧸ ⟮p⟯,(1:ℝ) :=
      le_trans (norm_sum_le _ _) <| Finset.sum_le_sum fun x _=>by
      rw [norm_mul,quotientTrace p hp |>.norm_apply,mul_one]
      exact QuadraticInitialBound.norm_finite_character_le_one χ x
    _ = _ := by simp [Ideal.absNorm_apply,Submodule.cardQuot_apply,Nat.card_eq_fintype_card]

lemma primeGauss_actual_norm [(⟮p⟯:EisIdeal).IsMaximal]
    (hg : goodLambda∉⟮p⟯) (hc : ringChar (Eis ⧸ ⟮p⟯)≠2) :
    ‖primeGauss p hp (actualSextic ⟮p⟯ hg) 1‖=
      Real.sqrt 𝒩 ⟮p⟯ := by
  let : Fintype <| Eis ⧸ ⟮p⟯ := Fintype.ofFinite _
  have hn := localGamma_norm_one p hp hg hc 1 (by decide) <| by decide
  rw [localGamma,ProbePhase.normalizedTraceGauss_eq_normalizedGauss] at hn
  simp only [pow_one,ProbeGauss.normalizedGauss,norm_div,Complex.norm_real,
    Real.norm_eq_abs,abs_of_nonneg <| Real.sqrt_nonneg _] at hn
  have hQ : (0:ℝ)<Ideal.absNorm ⟮p⟯ := by
    exact_mod_cast Nat.pos_of_ne_zero <| Ideal.absNorm_eq_zero_iff.not.mpr
      <| Ideal.span_singleton_eq_bot.not.mpr hp
  rw [show (Fintype.card <| Eis ⧸ ⟮p⟯:ℝ)=Ideal.absNorm ⟮p⟯ by
    rw [←Nat.card_eq_fintype_card];rfl] at hn
  simpa only [primeGauss,tsum_fintype,gaussSum,map_one,one_mul] using (div_eq_one_iff_eq (Real.sqrt_pos.mpr hQ).ne' |>.mp hn)

end

lemma gaussValuationTable_norm_le (Q : ℝ) (hQ : 1≤Q) (G : ℂ) (hG : ‖G‖≤Q)
    (r n j : ℕ) : ‖gaussValuationTable (Q:ℂ) G r n j‖≤2*Q^(n+1) := by
  have hQ0 : 0≤Q := by linarith
  have hn : Q^n≤Q^(n+1) := by simpa only [pow_succ] using
    (le_mul_of_one_le_right (pow_nonneg hQ0 n) hQ)
  have hpow (a : ℕ) : ‖(Q:ℂ)^a‖=Q^a := by simp [norm_pow,abs_of_nonneg hQ0]
  have hi (a : ℕ) : ‖(if a≤j then (Q:ℂ)^a else 0)‖≤Q^a := by
    split_ifs
    · exact hpow a |>.le
    · simpa using pow_nonneg hQ0 a
  unfold gaussValuationTable
  by_cases hr : 6∣r
  · rw [ite_eq_left hr]
    exact norm_sub_le _ _ |>.trans <| add_le_add (hi <| n+1) (hi n) |>.trans <| by linarith
  · rw [ite_eq_right hr]
    by_cases hj : j=n
    · rw [ite_eq_left hj,norm_mul,hpow]
      exact le_trans (mul_le_mul_of_nonneg_left hG <| pow_nonneg hQ0 n) <| by rw [←pow_succ];nlinarith [pow_nonneg hQ0 (n+1)]
    · rw [ite_eq_right hj,norm_zero]
      positivity

lemma positiveScalar_norm_le (p : Eis) (hp : Prime p) [(⟮p⟯:EisIdeal).IsMaximal]
    (hg : goodLambda∉⟮p⟯) (hc : ringChar (Eis ⧸ ⟮p⟯)≠2)
    (n k j : ℕ) (hk : k≤1) :
    ‖positiveScalar p hp.ne_zero (actualSextic ⟮p⟯ hg) n k j‖≤
      2*𝒩 ⟮p⟯^(n+1)*
        Real.sqrt 𝒩 ⟮p⟯^k := by
  have hP := Ideal.prime_span_singleton_iff.mpr hp
  have ht (r j : ℕ) := gaussValuationTable_norm_le 𝒩 ⟮p⟯ (by
    have hh := SmoothMobiusCorrection.prime_norm_two_le ⟨_,hP⟩
    change 2≤Ideal.absNorm ⟮p⟯ at hh
    exact_mod_cast (by omega : 1≤Ideal.absNorm ⟮p⟯))
    (primeGauss p hp.ne_zero (actualSextic ⟮p⟯ hg^r) 1)
    (primeGauss_norm_le p hp.ne_zero _ _) r n j
  rw [positiveScalar_actual_table p hp hg hc]
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hk with rfl|rfl
  · simpa only [ite_true,pow_zero,mul_one,Complex.ofReal_natCast] using ht (n+1) j
  · simp only [Nat.one_ne_zero,ite_false,true_and]
    split_ifs
    · rw [norm_mul,norm_mul,norm_inv,Complex.norm_eq_one_of_pow_eq_one (actualSextic_neg_one_sq _ hg) <| by decide,inv_one,one_mul,primeGauss_actual_norm p hp.ne_zero hg hc]
      simpa only [pow_one,mul_comm,Complex.ofReal_natCast] using
        mul_le_mul_of_nonneg_left (ht n <| j-1) <| Real.sqrt_nonneg 𝒩 ⟮p⟯
    · simp only [norm_zero,pow_one]
      positivity

end OAI.SevenEighths.ProbePrimePower

namespace OAI.SevenEighths.ProbeEuler

section

lemma sourceWeightedScalar_norm_le (Q : ℝ) (hQ : 0<Q)
    (eta a gamma C omega x w z scalar : ℂ) (heta : ‖eta‖≤1) (ha : ‖a‖≤1)
    (hgamma : ‖gamma‖=1) (hC : ‖C‖=1) (ho : ‖omega‖=1) (e l k m : ℕ) :
    ‖sourceWeightedScalar Q eta a gamma C omega x w z scalar e l k m‖≤
      ‖scalar‖*Q^(-(x.re+1/2)*(e:ℝ)-(1+3*x.re)*(l:ℝ)-w.re*(k:ℝ)-6*z.re*(m:ℝ)) := by
  let coeff := (-1:ℂ)^e*gamma^(-(e:ℤ))*eta^e*(a*C)^l*
    omega^((((e+3*l)*k:ℕ):ℤ)-(e*l+l.choose 2:ℕ))
  have hn : ‖coeff‖≤1 := by
    simp only [coeff,norm_mul,norm_pow,norm_zpow,hgamma,hC,ho,norm_neg,norm_one,
      one_pow,one_zpow,mul_one,one_mul]
    exact mul_le_of_le_one_left (by positivity) (pow_le_one₀ (norm_nonneg _) heta) |>.trans <| pow_le_one₀ (norm_nonneg _) ha
  change ‖coeff*scalar*(Q:ℂ)^_‖≤_
  rw [norm_mul,norm_mul,Complex.norm_cpow_eq_rpow_re_of_pos hQ]
  have he : (-(x+1/2)*(e:ℂ)-(1+3*x)*(l:ℂ)-w*(k:ℂ)-6*z*(m:ℂ)).re=
      -(x.re+1/2)*(e:ℝ)-(1+3*x.re)*(l:ℝ)-w.re*(k:ℝ)-6*z.re*(m:ℝ) := by simp
  rw [he]
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (norm_nonneg _) hn) <| by positivity

end

section
open ActualEisensteinCubic ConcretePrimeRowBridge
variable (p : Eis) (hp : Prime p) [(⟮p⟯:EisIdeal).IsMaximal]
  (hg : goodLambda∉⟮p⟯) (hc : ringChar (Eis ⧸ ⟮p⟯)≠2)

variable (eta a rho x w z : ℂ)

def ramifiedClosed (j : ℕ) : ℂ :=
  1+(1-coordV (Ideal.absNorm ⟮p⟯) z)*
    rowClosedMarked p hp hg eta a ((Ideal.absNorm ⟮p⟯:ℂ)^(-x))
      ((Ideal.absNorm ⟮p⟯:ℂ)^(-w)) (coordV (Ideal.absNorm ⟮p⟯) z) rho j

include hc in

theorem sourceRowSeries_ramified (hρ : rho^6=1)
    (hV : ‖coordV (Ideal.absNorm ⟮p⟯) z‖<1)
    (hR : ‖evenRatio (Ideal.absNorm ⟮p⟯) a
      ((Ideal.absNorm ⟮p⟯:ℂ)^(-x)) <| coordV (Ideal.absNorm ⟮p⟯) z‖<1)
    (hW : ‖rho*(Ideal.absNorm ⟮p⟯:ℂ)^(-w)‖<1)
    (j : ℕ) (hj0 : j≠0) (hj : j<6) :
    sourceRowSeries p hp hg eta a rho x w z j*(1-coordV (Ideal.absNorm ⟮p⟯) z)=
      ramifiedClosed p hp hg eta a rho x w z j := by
  rw [sourceRowSeries_eq_closed p hp hg hc eta a rho x w z hρ hV hR hW j hj,ite_eq_right hj0,add_zero]
  unfold ramifiedClosed
  have hn := one_sub_ne_zero_of_norm_lt_one _ hV
  field_simp

end
open scoped Classical
open ActualEisensteinCubic ConcretePrimeRowBridge
variable (p : Eis) (hp : Prime p) [(⟮p⟯:EisIdeal).IsMaximal]
  (hg : goodLambda∉⟮p⟯)

variable (eta a rho : ℂ)

section
variable (X W V : ℂ→ℂ) (t : ℂ) (hX : DifferentiableAt ℂ X t) (hW : DifferentiableAt ℂ W t)
  (hV : DifferentiableAt ℂ V t)
include hX hW hV

lemma rowMarkedTerm_differentiableAt (j e l k m : ℕ) :
    DifferentiableAt ℂ (fun s=>rowMarkedTerm p hp hg eta a (X s) (W s) (V s) rho j e l k m) t := by
  unfold rowMarkedTerm
  split_ifs
  · fun_prop
  · unfold rowWeightedScalar weightedScalar
    fun_prop

variable (hv : 1-V t≠0)
include hv

lemma rowBaseFinite_differentiableAt (j e l : ℕ) :
    DifferentiableAt ℂ (fun s=>rowBaseFinite p hp hg eta a (X s) (W s) (V s) rho j e l) t := by
  have hd (k m : ℕ) := rowMarkedTerm_differentiableAt p hp hg eta a rho X W V t hX hW hV j e l k m
  unfold rowBaseFinite
  fun_prop

lemma rowClosedMarked_differentiableAt (hr : 1-evenRatio (Ideal.absNorm ⟮p⟯) a (X t) (V t)≠0) (j : ℕ) :
    DifferentiableAt ℂ (fun s=>rowClosedMarked p hp hg eta a (X s) (W s) (V s) rho j) t := by
  have hd (e l : ℕ) := rowBaseFinite_differentiableAt p hp hg eta a rho X W V t hX hW hV hv j e l
  have hR : DifferentiableAt ℂ (fun s=>evenRatio (Ideal.absNorm ⟮p⟯) a (X s) <| V s) t := by
    unfold evenRatio
    fun_prop
  unfold rowClosedMarked
  fun_prop

end

lemma ramifiedClosed_differentiableAt (X W Z : ℂ→ℂ) (t : ℂ)
    (hX : DifferentiableAt ℂ X t) (hW : DifferentiableAt ℂ W t) (hZ : DifferentiableAt ℂ Z t)
    (hv : 1-coordV (Ideal.absNorm ⟮p⟯) (Z t)≠0)
    (hr : 1-coordR (Ideal.absNorm ⟮p⟯) (a^2) (X t) (Z t)≠0) (j : ℕ) :
    DifferentiableAt ℂ (fun s=>ramifiedClosed p hp hg eta a rho (X s) (W s) (Z s) j) t := by
  have hQ : (0:ℝ)<Ideal.absNorm ⟮p⟯ := by
    exact_mod_cast Nat.pos_of_ne_zero <| Ideal.absNorm_eq_zero_iff.not.mpr
      <| Ideal.span_singleton_eq_bot.not.mpr hp.ne_zero
  have hcx : DifferentiableAt ℂ (fun s=>(Ideal.absNorm ⟮p⟯:ℂ)^(-X s)) t := hX.neg.const_cpow <| Or.inl <| by exact_mod_cast hQ.ne'
  have hcw : DifferentiableAt ℂ (fun s=>(Ideal.absNorm ⟮p⟯:ℂ)^(-W s)) t := hW.neg.const_cpow <| Or.inl <| by exact_mod_cast hQ.ne'
  have hcv := coordV_differentiable _ hQ |>.differentiableAt.comp t hZ
  change DifferentiableAt ℂ (fun s=>coordV (Ideal.absNorm ⟮p⟯) <| Z s) t at hcv
  have hr' := evenRatio_eq_coordR 𝒩 ⟮p⟯ hQ a (X t) <| Z t
  simp only [Complex.ofReal_natCast] at hr'
  have hd := rowClosedMarked_differentiableAt p hp hg eta a rho _ _ _ t hcx hcw hcv hv
    (by rw [hr'];exact hr) j
  unfold ramifiedClosed
  fun_prop

end OAI.SevenEighths.ProbeEuler
