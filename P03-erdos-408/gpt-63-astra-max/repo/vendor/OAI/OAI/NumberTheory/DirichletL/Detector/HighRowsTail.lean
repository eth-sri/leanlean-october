module

public import OAI.NumberTheory.DirichletL.Detector.HighRowsSeries
public import OAI.NumberTheory.DirichletL.Detector.HighRowsDiagonal

@[expose] public noncomputable section

namespace OAI
open scoped Classical

namespace SevenEighths.ProbePrimePower
open ActualEisensteinCubic CompletedGauss ConcretePrimeRowBridge

lemma geometric_indicator_summable (V A : ℂ) (hV : ‖V‖<1) (p : ℕ→Prop) :
    Summable fun m=>(if p m then A else 0)*V^m := by
  convert (hasSum_geometric_of_norm_lt_one hV |>.summable.mul_left A |>.indicator {m | p m}) using 1
  funext m
  by_cases hm : p m <;> simp [hm]

lemma gaussValuationTable_geometric_summable (Q G V : ℂ) (hV : ‖V‖<1)
    (r n : ℕ) (j : ℕ→ℕ) :
    Summable fun m=>gaussValuationTable Q G r n (j m)*V^m := by
  by_cases hr : 6∣r
  · have ha := geometric_indicator_summable V (Q^(n+1)) hV (n+1≤j ·)
    have hb := geometric_indicator_summable V (Q^n) hV (n≤j ·)
    convert ha.sub hb using 1
    funext m
    simp only [gaussValuationTable,ite_eq_left hr,sub_mul]
    split_ifs <;> rfl
  · convert geometric_indicator_summable V (Q^n*G) hV (j ·=n) using 1
    funext m
    simp only [gaussValuationTable,ite_eq_right hr]
    split_ifs <;> rfl

theorem positiveScalar_geometric_summable (p : Eis) (hp : Prime p)
    [(⟮p⟯ : EisIdeal).IsMaximal]
    (hg : goodLambda ∉ ⟮p⟯) (hc : ringChar (Eis ⧸ ⟮p⟯) ≠ 2)
    (n k : ℕ) (j : ℕ→ℕ) (V : ℂ) (hV : ‖V‖<1) :
    Summable fun m=>positiveScalar p hp.ne_zero (actualSextic ⟮p⟯ hg) n k (j m)*V^m := by
  simp only [positiveScalar_actual_table p hp hg hc]
  by_cases hk : k=0
  · simp only [ite_eq_left hk]
    apply gaussValuationTable_geometric_summable <;> assumption
  · simp only [ite_eq_right hk]
    have hs := (gaussValuationTable_geometric_summable (Ideal.absNorm ⟮p⟯)
      (primeGauss p hp.ne_zero (actualSextic ⟮p⟯ hg^n) 1) V hV n n (j ·-1)).mul_left
      <| ((actualSextic ⟮p⟯ hg <| -1)⁻¹)*primeGauss p hp.ne_zero (actualSextic ⟮p⟯ hg) 1
    convert hs.indicator {m | k=1 ∧ 1≤j m} using 1
    funext m
    by_cases hm : k=1 ∧ 1≤j m <;> simp [hm,mul_assoc]

end SevenEighths.ProbePrimePower

namespace SevenEighths.ProbeEuler
open ActualEisensteinCubic CompletedGauss ConcretePrimeRowBridge ProbePrimePower
variable (p : Eis) (hp : Prime p) [(⟮p⟯ : EisIdeal).IsMaximal]
  (hg : goodLambda ∉ ⟮p⟯) (hc : ringChar (Eis ⧸ ⟮p⟯) ≠ 2)
include hc

variable (eta a X W V rho : ℂ)

theorem rowMarkedTerm_frequency_summable (hV : ‖V‖<1)
    (j e l k : ℕ) : Summable (rowMarkedTerm p hp hg eta a X W V rho j e l k ·) := by
  by_cases ht : e+3*l=0
  · simp only [rowMarkedTerm,ite_eq_left ht,summable_zero]
  · simp only [rowMarkedTerm,ite_eq_right ht,rowWeightedScalar,weightedScalar]
    have hs := SevenEighths.ProbePrimePower.positiveScalar_geometric_summable p hp hg hc (e+3*l-1) k (j+6*·) V hV
    convert hs.mul_left <| rho^k/rho^(e+3*l) *
      ((-eta*X/primeGauss p hp.ne_zero (actualSextic ⟮p⟯ hg) 1)^e *
        (a*X^3/(Ideal.absNorm ⟮p⟯:ℂ))^l *
        localCubePhase (star <| localGamma p hp.ne_zero hg 3)
          (actualSextic ⟮p⟯ hg <| -1) e l k) *W^k using 1
    funext m
    ring

variable (hρ : rho^6=1) (hV : ‖V‖<1) (hR : ‖evenRatio (Ideal.absNorm ⟮p⟯) a X V‖<1)
  (j e l k : ℕ) (hj : j<6) (ht : 0<e+3*l)
include hj ht

theorem rowMarkedTerm_zero_lower_edge :
    rowMarkedTerm p hp hg eta a X W V rho j e (l+2) k 0=0 := by
  unfold rowMarkedTerm
  rw [ite_eq_right <| by omega,positiveScalar_zero_below p hp hg hc _ _ _ <| by omega,
    rowWeightedScalar_zero]

include hρ hV hR in
theorem rowMarkedFamily_hasSum :
    HasSum (fun r=>∑' m,rowMarkedTerm p hp hg eta a X W V rho j e (l+2*r) k m)
      <| (∑' m,rowMarkedTerm p hp hg eta a X W V rho j e l k m)/
        (1-evenRatio (Ideal.absNorm ⟮p⟯) a X V) := by
  apply diagonal_recurrence_hasSum
  · intro r m
    exact rowMarkedTerm_step p hp hg hc eta a X W V rho hρ j e (l+2*r) k m <| by omega
  · intro r
    exact rowMarkedTerm_zero_lower_edge p hp hg hc eta a X W V rho j e (l+2*r) k hj <| by omega
  · exact rowMarkedTerm_frequency_summable p hp hg hc eta a X W V rho hV j e l k
  · exact hR

end SevenEighths.ProbeEuler

end OAI

namespace OAI.SevenEighths.ProbeEuler
open scoped Classical
open ActualEisensteinCubic ConcretePrimeRowBridge
variable (p : Eis) (hp : Prime p) [(⟮p⟯:EisIdeal).IsMaximal]
  (hg : goodLambda∉⟮p⟯) (hc : ringChar (Eis ⧸ ⟮p⟯)≠2)

variable (eta a X W V rho : ℂ)

def rowInner (j e l : ℕ) : ℂ :=
  ∑' k, ∑' m,rowMarkedTerm p hp hg eta a X W V rho j e l k m

def rowMarkedSeries (j : ℕ) : ℂ :=
  ∑ e : Fin 2, ∑' l,rowInner p hp hg eta a X W V rho j e.val l

lemma rowInner_two (j e l : ℕ) :
    rowInner p hp hg eta a X W V rho j e l=
      (∑' m,rowMarkedTerm p hp hg eta a X W V rho j e l 0 m)+
      (∑' m,rowMarkedTerm p hp hg eta a X W V rho j e l 1 m) := by
  apply tsum_two_of_rest_zero
  intro k
  simp only [rowMarkedTerm_higher_outer,tsum_zero]

@[simp] lemma rowInner_zero (j : ℕ) :
    rowInner p hp hg eta a X W V rho j 0 0=0 := by
  simp only [rowInner,rowMarkedTerm,mul_zero,add_zero,ite_true,tsum_zero]

variable (hρ : rho^6=1) (hV : ‖V‖<1) (hR : ‖evenRatio (Ideal.absNorm ⟮p⟯) a X V‖<1)
include hρ hV hR

include hc in
theorem rowInner_family_hasSum (j e l : ℕ) (hj : j<6) (ht : 0<e+3*l) :
    HasSum (fun r=>rowInner p hp hg eta a X W V rho j e <| l+2*r)
      <| rowInner p hp hg eta a X W V rho j e l/(1-evenRatio (Ideal.absNorm ⟮p⟯) a X V) := by
  have h0 := rowMarkedFamily_hasSum p hp hg hc eta a X W V rho hρ hV hR j e l 0 hj ht
  convert h0.add <| rowMarkedFamily_hasSum p hp hg hc eta a X W V rho hρ hV hR j e l 1 hj ht using 1
  · funext r
    apply rowInner_two
  · rw [rowInner_two,add_div]

include hc in

theorem rowMarkedSeries_four_families (j : ℕ) (hj : j<6) :
    rowMarkedSeries p hp hg eta a X W V rho j=
      (rowInner p hp hg eta a X W V rho j 0 2+
       rowInner p hp hg eta a X W V rho j 1 0+
       rowInner p hp hg eta a X W V rho j 0 1+
       rowInner p hp hg eta a X W V rho j 1 1)/
        (1-evenRatio (Ideal.absNorm ⟮p⟯) a X V) := by
  have h02 := rowInner_family_hasSum p hp hg hc eta a X W V rho hρ hV hR j 0 2 hj <| by omega
  have h10 := rowInner_family_hasSum p hp hg hc eta a X W V rho hρ hV hR j 1 0 hj <| by omega
  have h01 := rowInner_family_hasSum p hp hg hc eta a X W V rho hρ hV hR j 0 1 hj <| by omega
  have h11 := rowInner_family_hasSum p hp hg hc eta a X W V rho hρ hV hR j 1 1 hj <| by omega
  have he0 : HasSum (fun r=>rowInner p hp hg eta a X W V rho j 0 <| 2*r)
      <| rowInner p hp hg eta a X W V rho j 0 2/(1-evenRatio (Ideal.absNorm ⟮p⟯) a X V) := by
    have hshift : HasSum (fun r=>rowInner p hp hg eta a X W V rho j 0 <| 2*(r+1))
        <| rowInner p hp hg eta a X W V rho j 0 2/(1-evenRatio (Ideal.absNorm ⟮p⟯) a X V) := by
      convert h02 using 1
      funext r
      congr 1
      omega
    simpa only [Finset.sum_range_one,mul_zero,rowInner_zero,zero_add] using (hshift.sum_range_add (f:=fun r=>rowInner p hp hg eta a X W V rho j 0 <| 2*r) (k:=1))
  have he1 : HasSum (fun r=>rowInner p hp hg eta a X W V rho j 1 <| 2*r)
      <| rowInner p hp hg eta a X W V rho j 1 0/(1-evenRatio (Ideal.absNorm ⟮p⟯) a X V) := by
    simpa only [zero_add] using h10
  have ho0 : HasSum (fun r=>rowInner p hp hg eta a X W V rho j 0 <| 2*r+1)
      <| rowInner p hp hg eta a X W V rho j 0 1/(1-evenRatio (Ideal.absNorm ⟮p⟯) a X V) := by
    simpa only [Nat.add_comm 1] using h01
  have ho1 : HasSum (fun r=>rowInner p hp hg eta a X W V rho j 1 <| 2*r+1)
      <| rowInner p hp hg eta a X W V rho j 1 1/(1-evenRatio (Ideal.absNorm ⟮p⟯) a X V) := by
    simpa only [Nat.add_comm 1] using h11
  unfold rowMarkedSeries
  simp only [Fin.sum_univ_two,Fin.val_zero,Fin.val_one]
  rw [he0.even_add_odd ho0 |>.tsum_eq,he1.even_add_odd ho1 |>.tsum_eq]
  ring

end OAI.SevenEighths.ProbeEuler

namespace OAI
open scoped Classical

namespace SevenEighths.ProbePrimePower
open ActualEisensteinCubic CompletedGauss ConcretePrimeRowBridge

lemma gaussValuationTable_above (Q G : ℂ) (r n j : ℕ) (hj : n+1≤j) :
    gaussValuationTable Q G r n j=if 6∣r then Q^(n+1)-Q^n else 0 := by
  unfold gaussValuationTable
  by_cases hd : 6∣r
  · grind
  grind

theorem positiveScalar_stable_large (p : Eis) (hp : Prime p)
    [(⟮p⟯:EisIdeal).IsMaximal] (hg : goodLambda∉⟮p⟯)
    (hc : ringChar (Eis ⧸ ⟮p⟯)≠2) (n k j j' : ℕ)
    (hj : n+1<j) (hj' : n+1<j') :
    positiveScalar p hp.ne_zero (actualSextic ⟮p⟯ hg) n k j=
      positiveScalar p hp.ne_zero (actualSextic ⟮p⟯ hg) n k j' := by
  simp only [positiveScalar_actual_table p hp hg hc,
    show 1≤j by omega,show 1≤j' by omega,and_true,
    gaussValuationTable_above _ _ _ n j <| by omega,
    gaussValuationTable_above _ _ _ n j' <| by omega,
    gaussValuationTable_above _ _ _ n (j-1) <| by omega,
    gaussValuationTable_above _ _ _ n (j'-1) <| by omega]

end SevenEighths.ProbePrimePower

namespace SevenEighths.ProbeEuler
open ActualEisensteinCubic CompletedGauss ConcretePrimeRowBridge ProbePrimePower
variable (p : Eis) (hp : Prime p) [(⟮p⟯:EisIdeal).IsMaximal]
  (hg : goodLambda∉⟮p⟯) (hc : ringChar (Eis ⧸ ⟮p⟯)≠2)
include hc

variable (eta a X W V rho : ℂ)

theorem rowMarkedTerm_base_tail (j e l k m : ℕ) (ht : 0<e+3*l) (ht6 : e+3*l≤6) :
    rowMarkedTerm p hp hg eta a X W V rho j e l k (m+2)=
      rowMarkedTerm p hp hg eta a X W V rho j e l k 2*V^m := by
  unfold rowMarkedTerm
  rw [ite_eq_right <| by omega,ite_eq_right <| by omega,
    SevenEighths.ProbePrimePower.positiveScalar_stable_large p hp hg hc (e+3*l-1) k (j+6*(m+2)) (j+6*2) (by omega) <| by omega]
  unfold rowWeightedScalar weightedScalar
  ring

theorem rowInner_base_rational (hV : ‖V‖<1)
    (j e l : ℕ) (ht : 0<e+3*l) (ht6 : e+3*l≤6) :
    rowInner p hp hg eta a X W V rho j e l=
      ∑ k : Fin 2,
        (rowMarkedTerm p hp hg eta a X W V rho j e l k.val 0+
         rowMarkedTerm p hp hg eta a X W V rho j e l k.val 1+
         rowMarkedTerm p hp hg eta a X W V rho j e l k.val 2/(1-V)) := by
  have hsum (k : ℕ) : (∑' m,rowMarkedTerm p hp hg eta a X W V rho j e l k m)=
      rowMarkedTerm p hp hg eta a X W V rho j e l k 0+
      rowMarkedTerm p hp hg eta a X W V rho j e l k 1+
      rowMarkedTerm p hp hg eta a X W V rho j e l k 2/(1-V) := by
    have ht' : HasSum (fun m=>rowMarkedTerm p hp hg eta a X W V rho j e l k <| m+2)
        <| rowMarkedTerm p hp hg eta a X W V rho j e l k 2/(1-V) := by
      have hgeo := hasSum_geometric_of_norm_lt_one hV |>.mul_left <| rowMarkedTerm p hp hg eta a X W V rho j e l k 2
      rw [←div_eq_mul_inv] at hgeo
      convert hgeo using 1
      funext m
      exact rowMarkedTerm_base_tail p hp hg hc eta a X W V rho j e l k m ht ht6
    have h := ht'.sum_range_add (f:=rowMarkedTerm p hp hg eta a X W V rho j e l k) (k:=2)
    simpa only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add] using h.tsum_eq
  rw [rowInner_two,hsum 0,hsum 1]
  simp

end SevenEighths.ProbeEuler

end OAI
