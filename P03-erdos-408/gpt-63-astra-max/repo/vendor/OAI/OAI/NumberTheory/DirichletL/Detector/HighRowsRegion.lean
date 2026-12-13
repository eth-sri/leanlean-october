module

public import OAI.NumberTheory.DirichletL.Detector.HighRowsPrime
public import OAI.NumberTheory.DirichletL.Detector.HighRowsTail
public import OAI.NumberTheory.DirichletL.Detector.HighEulerRational

@[expose] public noncomputable section

namespace OAI.SevenEighths.ProbeEuler

section
open scoped Classical
open ActualEisensteinCubic CompletedGauss ConcretePrimeRowBridge ProbePrimePower
variable (p : Eis) (hp : Prime p) [(⟮p⟯:EisIdeal).IsMaximal]
  (hg : goodLambda∉⟮p⟯)

def rowZeroIndexTerm (χ : MulChar (Eis ⧸ ⟮p⟯) ℂ) (W V : ℂ) (j k m : ℕ) : ℂ :=
  (if k=0 then 1 else (χ^k) <| Ideal.Quotient.mk _ <| p^(j+6*m))*W^k*V^m

theorem sourceRowTerm_zero (eta a rho x w z : ℂ) (j k m : ℕ) :
    sourceRowTerm p hp hg eta a rho x w z j 0 0 k m=
      rowZeroIndexTerm p (actualSextic ⟮p⟯ hg)
        (rho*(Ideal.absNorm ⟮p⟯:ℂ)^(-w))
        (coordV (Ideal.absNorm ⟮p⟯) z) j k m := by
  unfold sourceRowTerm
  rw [sourceWeightedScalar_actual p hp hg]
  simp only [rowZeroIndexTerm,sourceScalar,weightedScalar,localCubePhase,
    coordV,Complex.ofReal_natCast,mul_zero,add_zero,pow_zero,one_mul,mul_one,
    zero_mul,Nat.choose_zero_succ,ite_true,div_one,mul_pow]
  ring

variable (χ : MulChar (Eis ⧸ ⟮p⟯) ℂ) (W V : ℂ)

omit [⟮p⟯.IsMaximal] in
lemma rowZeroIndex_zero (j : ℕ) (hV : ‖V‖<1) :
    HasSum (rowZeroIndexTerm p χ W V j 0 ·) <| 1/(1-V) := by
  simpa only [rowZeroIndexTerm,ite_true,pow_zero,one_mul,one_div] using
    hasSum_geometric_of_norm_lt_one hV

include hp in
theorem rowZeroIndex_pos_ramified
    (j k m : ℕ) (hj : j≠0) (hk : k≠0) : rowZeroIndexTerm p χ W V j k m=0 := by
  rw [rowZeroIndexTerm,ite_eq_right hk,zero_index_scalar p hp χ k (j+6*m) hk,
    ite_eq_right <| by omega,zero_mul,zero_mul]

include hp in
theorem rowZeroIndexSeries_eq (j : ℕ) (hW : ‖W‖<1) (hV : ‖V‖<1) :
    (∑' k,∑' m,rowZeroIndexTerm p χ W V j k m)=
      1/(1-V)+(if j=0 then W/(1-W) else 0) := by
  by_cases hj : j=0
  · subst j
    simp only [rowZeroIndexTerm,zero_add,ite_true]
    apply zeroIndexSeries_eq <;> assumption
  · rw [ite_eq_right hj,add_zero, tsum_eq_single 0]
    · exact rowZeroIndex_zero p χ W V j hV |>.tsum_eq
    · intro k hk
      simp only [rowZeroIndex_pos_ramified p hp χ W V j k _ hj hk,tsum_zero]

end
open scoped Classical
open ActualEisensteinCubic CompletedGauss ConcretePrimeRowBridge
variable (p : Eis) (hp : Prime p) [(⟮p⟯:EisIdeal).IsMaximal]
  (hg : goodLambda∉⟮p⟯) (hc : ringChar (Eis ⧸ ⟮p⟯)≠2)

section
variable (eta a X W V rho : ℂ)

def rowBaseFinite (j e l : ℕ) : ℂ :=
  ∑ k : Fin 2,
    (rowMarkedTerm p hp hg eta a X W V rho j e l k.val 0+
     rowMarkedTerm p hp hg eta a X W V rho j e l k.val 1+
     rowMarkedTerm p hp hg eta a X W V rho j e l k.val 2/(1-V))

def rowClosedMarked (j : ℕ) : ℂ :=
  (rowBaseFinite p hp hg eta a X W V rho j 0 2+
   rowBaseFinite p hp hg eta a X W V rho j 1 0+
   rowBaseFinite p hp hg eta a X W V rho j 0 1+
   rowBaseFinite p hp hg eta a X W V rho j 1 1)/
    (1-evenRatio (Ideal.absNorm ⟮p⟯) a X V)

variable (hρ : rho^6=1) (hV : ‖V‖<1) (hR : ‖evenRatio (Ideal.absNorm ⟮p⟯) a X V‖<1)
  (j : ℕ) (hj : j<6)
include hρ hV hR hj

include hc in
theorem rowMarkedSeries_eq_closed :
    rowMarkedSeries p hp hg eta a X W V rho j=rowClosedMarked p hp hg eta a X W V rho j := by
  rw [rowMarkedSeries_four_families p hp hg hc eta a X W V rho hρ hV hR j hj]
  unfold rowClosedMarked rowBaseFinite
  rw [rowInner_base_rational p hp hg hc eta a X W V rho hV j 0 2 (by omega) <| by omega,
    rowInner_base_rational p hp hg hc eta a X W V rho hV j 1 0 (by omega) <| by omega,
    rowInner_base_rational p hp hg hc eta a X W V rho hV j 0 1 (by omega) <| by omega,
    rowInner_base_rational p hp hg hc eta a X W V rho hV j 1 1 (by omega) <| by omega]

include hc in
lemma rowInner_zero_squarefree_summable : Summable <| rowInner p hp hg eta a X W V rho j 0 := by
  have h02 := rowInner_family_hasSum p hp hg hc eta a X W V rho hρ hV hR j 0 2 hj <| by omega
  have h01 := rowInner_family_hasSum p hp hg hc eta a X W V rho hρ hV hR j 0 1 hj <| by omega
  have hs : HasSum (fun r=>rowInner p hp hg eta a X W V rho j 0 <| 2*(r+1))
      <| rowInner p hp hg eta a X W V rho j 0 2/(1-evenRatio (Ideal.absNorm ⟮p⟯) a X V) := by
    convert h02 using 1
    funext r
    congr 1
    omega
  have he := hs.sum_range_add (f:=fun r=>rowInner p hp hg eta a X W V rho j 0 <| 2*r) (k:=1)
  exact he.even_add_odd (by
    simpa only [Nat.add_comm 1] using h01) |>.summable

end

variable (eta a rho x w z : ℂ)

def sourceRowSeries (j : ℕ) : ℂ :=
  ∑ e : Fin 2,∑' l,∑' k,∑' m,sourceRowTerm p hp hg eta a rho x w z j e.val l k m

include hc in

theorem sourceRowSeries_eq_closed (hρ : rho^6=1)
    (hV : ‖coordV (Ideal.absNorm ⟮p⟯) z‖<1)
    (hR : ‖evenRatio (Ideal.absNorm ⟮p⟯) a
      ((Ideal.absNorm ⟮p⟯:ℂ)^(-x)) <| coordV (Ideal.absNorm ⟮p⟯) z‖<1)
    (hW : ‖rho*(Ideal.absNorm ⟮p⟯:ℂ)^(-w)‖<1) (j : ℕ) (hj : j<6) :
    sourceRowSeries p hp hg eta a rho x w z j=
      1/(1-coordV (Ideal.absNorm ⟮p⟯) z)+
      (if j=0 then rho*(Ideal.absNorm ⟮p⟯:ℂ)^(-w)/
        (1-rho*(Ideal.absNorm ⟮p⟯:ℂ)^(-w)) else 0)+
      rowClosedMarked p hp hg eta a ((Ideal.absNorm ⟮p⟯:ℂ)^(-x))
        ((Ideal.absNorm ⟮p⟯:ℂ)^(-w)) (coordV (Ideal.absNorm ⟮p⟯) z) rho j := by
  let X := (Ideal.absNorm ⟮p⟯:ℂ)^(-x)
  let W := (Ideal.absNorm ⟮p⟯:ℂ)^(-w)
  let V := coordV (Ideal.absNorm ⟮p⟯) z
  let Z0 := 1/(1-V)+(if j=0 then rho*W/(1-rho*W) else 0)
  have he0 (l : ℕ) : (∑' k,∑' m,sourceRowTerm p hp hg eta a rho x w z j 0 l k m)=
      rowInner p hp hg eta a X W V rho j 0 l+(if l=0 then Z0 else 0) := by
    by_cases hl : l=0
    · subst l
      simp only [sourceRowTerm_zero,rowInner_zero,ite_true,zero_add]
      apply rowZeroIndexSeries_eq <;> assumption
    · rw [ite_eq_right hl,add_zero]
      apply tsum_congr
      intro k
      apply tsum_congr
      intro m
      exact sourceRowTerm_pos p hp hg eta a rho x w z j 0 l k m <| by omega
  have he1 (l : ℕ) : (∑' k,∑' m,sourceRowTerm p hp hg eta a rho x w z j 1 l k m)=
      rowInner p hp hg eta a X W V rho j 1 l := by
    apply tsum_congr
    intro k
    apply tsum_congr
    intro m
    exact sourceRowTerm_pos p hp hg eta a rho x w z j 1 l k m <| by omega
  have hs := rowInner_zero_squarefree_summable p hp hg hc eta a X W V rho hρ hV hR j hj
  have hc' := rowMarkedSeries_eq_closed p hp hg hc eta a X W V rho hρ hV hR j hj
  unfold rowMarkedSeries at hc'
  simp only [Fin.sum_univ_two,Fin.val_zero,Fin.val_one] at hc'
  unfold sourceRowSeries
  simp only [Fin.sum_univ_two,Fin.val_zero,Fin.val_one,he0,he1]
  rw [hs.tsum_add (hasSum_ite_eq 0 Z0).summable,tsum_ite_eq]
  rw [←hc']
  ring

end OAI.SevenEighths.ProbeEuler

namespace OAI.SevenEighths.ProbePhysical
open scoped Classical
open ActualEisensteinCubic CompletedGauss ConcretePrimeRowBridge ProbePrimePower CubicEisenstein

theorem actualSextic_unit_six (p b : Eis) [(⟮p⟯:EisIdeal).IsMaximal]
    (hg : goodLambda∉⟮p⟯) (hc : ringChar (Eis ⧸ ⟮p⟯)≠2)
    (hb : IsCoprime b p) :
    (actualSextic ⟮p⟯ hg <| Ideal.Quotient.mk _ b)^6=1 := by
  have h := congrArg (· <| Ideal.Quotient.mk _ b) <| actualSextic_six _ hg hc
  simpa only [MulChar.pow_apply' _ (by decide : (6:ℕ)≠0),
    MulChar.one_apply <| (isUnit_quotient_span_iff p b).mpr hb.symm] using h

end OAI.SevenEighths.ProbePhysical

namespace OAI.SevenEighths.ProbeEuler
open scoped Classical
open ActualEisensteinCubic ConcretePrimeRowBridge
variable (p : Eis) (hp : Prime p) [(⟮p⟯:EisIdeal).IsMaximal]
  (hg : goodLambda∉⟮p⟯) (hc : ringChar (Eis ⧸ ⟮p⟯)≠2)

section
variable (eta a X W V rho : ℂ)

lemma rowMarkedTerm_unramified (e l k m : ℕ) :
    rowMarkedTerm p hp hg eta a X W V rho 0 e l k m=
      principalMarkedTerm p hp hg (eta/rho) (a/rho^3) X (rho*W) V e l k m := by
  unfold rowMarkedTerm principalMarkedTerm
  split_ifs
  · rfl
  · simp only [zero_add,rowWeightedScalar_parameters]

lemma rowMarkedSeries_unramified :
    rowMarkedSeries p hp hg eta a X W V rho 0=
      principalMarkedSeries p hp hg (eta/rho) (a/rho^3) X (rho*W) V := by
  unfold rowMarkedSeries principalMarkedSeries rowInner principalInner
  apply Finset.sum_congr rfl
  intro e he
  apply tsum_congr
  intro l
  apply tsum_congr
  intro k
  apply tsum_congr
  intro m
  apply rowMarkedTerm_unramified

include hc in
lemma rowClosedMarked_unramified (hρ : rho^6=1)
    (hV : ‖V‖<1) (hR : ‖evenRatio (Ideal.absNorm ⟮p⟯) a X V‖<1) :
    rowClosedMarked p hp hg eta a X W V rho 0=
      markedFactor (evenRatio (Ideal.absNorm ⟮p⟯) a X V) V
        (Ideal.absNorm ⟮p⟯:ℂ)⁻¹
        (eta*((Ideal.absNorm ⟮p⟯:ℂ)-1)*X*W)
        (-(eta/rho)*X+rho*W*evenRatio (Ideal.absNorm ⟮p⟯) a X V) 1 := by
  have hn : rho≠0 := by intro h; simp [h] at hρ
  rw [←rowMarkedSeries_eq_closed p hp hg hc eta a X W V rho hρ hV hR 0 <| by decide,
    rowMarkedSeries_unramified p hp hg,
    principalMarkedSeries_eq p hp hg hc _ _ _ _ _ hV
      <| by simpa only [evenRatio_unit _ _ _ _ _ hρ] using hR,
    evenRatio_unit _ _ _ _ _ hρ]
  congr 1
  field_simp

end

include hc in

theorem sourceRowSeries_unramified_euler (eta a rho x w z : ℂ) (hρ : rho^6=1)
    (hV : ‖coordV (Ideal.absNorm ⟮p⟯) z‖<1)
    (hR : ‖coordR (Ideal.absNorm ⟮p⟯) (a^2) x z‖<1)
    (hW : ‖coordW (Ideal.absNorm ⟮p⟯) rho w‖<1)
    (hD : 1-coordD (Ideal.absNorm ⟮p⟯) eta rho x≠0) :
    let Q : ℝ := Ideal.absNorm ⟮p⟯
    sourceRowSeries p hp hg eta a rho x w z 0=
      (1-coordD Q eta rho x)/((1-coordV Q z)*(1-coordW Q rho w))*
        unramifiedClosed Q (a^2) eta rho x w z := by
  dsimp only
  have hQ : (0:ℝ)<Ideal.absNorm ⟮p⟯ := by
    exact_mod_cast Nat.pos_of_ne_zero <| Ideal.absNorm_eq_zero_iff.not.mpr
      <| Ideal.span_singleton_eq_bot.not.mpr hp.ne_zero
  have hr := evenRatio_eq_coordR 𝒩 ⟮p⟯ hQ a x z
  simp only [Complex.ofReal_natCast] at hr
  have hr' : ‖evenRatio (Ideal.absNorm ⟮p⟯) a
      ((Ideal.absNorm ⟮p⟯:ℂ)^(-x)) <| coordV (Ideal.absNorm ⟮p⟯) z‖<1 := by
    rw [hr]; exact hR
  rw [sourceRowSeries_eq_closed p hp hg hc eta a rho x w z hρ hV hr' hW 0 <| by decide]
  rw [rowClosedMarked_unramified p hp hg hc _ _ _ _ _ _ hρ hV hr',hr]
  have hk := coordK_eq_geometric 𝒩 ⟮p⟯ hQ eta x w
  simp only [Complex.ofReal_natCast] at hk
  rw [←hk]
  have hinv : rho⁻¹=star rho := Complex.inv_eq_conj <| Complex.norm_eq_one_of_pow_eq_one hρ <| by decide
  have hv := one_sub_ne_zero_of_norm_lt_one _ hV
  have hw := one_sub_ne_zero_of_norm_lt_one _ hW
  simp only [ite_true,div_eq_mul_inv,hinv]
  unfold unramifiedClosed ProbeLocal.continuedCorrection
  dsimp only
  simp only [coordW,coordD,Complex.ofReal_natCast] at hD hw ⊢
  field_simp [hD,hv,hw]
  ; ring

end OAI.SevenEighths.ProbeEuler

namespace OAI.SevenEighths.ProbePhysical
open ActualEisensteinCubic CanonicalQuadraticSieve CompletedGauss ProbeEuler ProbeRow
open ConcretePrimeRowBridge

variable (η : HeckeFamily.Character) (p : Eis) (hp : Prime p) [(⟮p⟯:EisIdeal).IsMaximal]
  (hg : goodLambda∉⟮p⟯) (hc : ringChar (Eis ⧸ ⟮p⟯)≠2)
  (hprimary : goodLambda^2∣p-1) (hs : Supported ⟮p⟯) (b : Eis) (hb : IsCoprime b p)
  (x w z : ℂ) (hx : 3/2<x.re) (hw : 2<w.re) (hz : 1/6<z.re)
include hp hc hb hx hw hz

lemma row_initial_geometric :
    let Q : ℝ := Ideal.absNorm ⟮p⟯
    let rho := actualSextic ⟮p⟯ hg <| Ideal.Quotient.mk _ b
    ‖coordV Q z‖<1 ∧ ‖coordR Q (actualACube η p^2) x z‖<1 ∧
      ‖coordW Q rho w‖<1 ∧ ‖coordD Q (targetMonoid η p) rho x‖<1 := by
  dsimp only
  have hQ2 : (2:ℝ)≤Ideal.absNorm ⟮p⟯ := by
    exact_mod_cast SmoothMobiusCorrection.prime_norm_two_le ⟨_,((Ideal.prime_span_singleton_iff).mpr hp)⟩
  have hQ0 : (0:ℝ)<Ideal.absNorm ⟮p⟯ := by linarith
  have hQ1 : (1:ℝ)<Ideal.absNorm ⟮p⟯ := by linarith
  have hn :=
    Complex.norm_eq_one_of_pow_eq_one (actualSextic_unit_six p b hg hc hb) (by decide) |>.le
  refine ⟨?_,?_,?_,?_⟩
  · rw [coordV_norm _ hQ0]
    exact Real.rpow_lt_one_of_one_lt_of_neg hQ1 <| by linarith
  · rw [actualACube_sq]
    apply coordR_norm_le _ hQ0 _ x z (actualAPhase_norm_le_one η p) |>.trans_lt
    exact Real.rpow_lt_one_of_one_lt_of_neg hQ1 <| by linarith
  · apply coordW_norm_le _ hQ0 _ w hn |>.trans_lt
    exact Real.rpow_lt_one_of_one_lt_of_neg hQ1 <| by linarith
  · apply coordD_norm_le _ hQ0 _ _ x (targetMonoid_norm_le_one η p) hn |>.trans_lt
    exact Real.rpow_lt_one_of_one_lt_of_neg hQ1 <| by linarith

include hprimary hs in
theorem idealRowHighLocalFactor_unramified :
    let Q : ℝ := Ideal.absNorm ⟮p⟯
    let rho := actualSextic ⟮p⟯ hg <| Ideal.Quotient.mk _ b
    idealRowHighLocalFactor η b ⟮p⟯ x w z=
      (1-coordD Q (targetMonoid η p) rho x)/((1-coordV Q z)*(1-coordW Q rho w))*
        unramifiedClosed Q (actualAPhase η p) (targetMonoid η p) rho x w z := by
  have hd := row_initial_geometric η p hp hg hc b hb x w z hx hw hz
  dsimp only at hd ⊢
  have he := idealRowHighLocalFactor_eq_source η p hp hg hc hprimary hs b hb 0 x w z
  simp only [pow_zero,mul_one] at he
  rw [he]
  simpa only [actualACube_sq,sourceRowSeries] using
    sourceRowSeries_unramified_euler p hp hg hc (targetMonoid η p) (actualACube η p)
      _ x w z (actualSextic_unit_six p b hg hc hb) hd.1 hd.2.1 hd.2.2.1
      <| one_sub_ne_zero_of_norm_lt_one _ hd.2.2.2

end OAI.SevenEighths.ProbePhysical
