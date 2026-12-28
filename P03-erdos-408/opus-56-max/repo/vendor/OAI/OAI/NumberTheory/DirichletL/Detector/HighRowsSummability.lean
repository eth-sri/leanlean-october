module

public import OAI.NumberTheory.DirichletL.Detector.HighRowsSeries
public import OAI.NumberTheory.DirichletL.Detector.HighRowsDiagonal

public section

namespace OAI

open scoped Classical

namespace SevenEighths.ProbePrimePower

lemma geometric_indicator_summable (V A : ℂ) (hV : ‖V‖<1) (p : ℕ→Prop) :
    Summable (fun m=>(if p m then A else 0)*V^m) := by
  convert ((hasSum_geometric_of_norm_lt_one hV).summable.mul_left A).indicator {m | p m} using 1
  funext m
  by_cases hm : p m <;> simp [hm]

lemma gaussValuationTable_geometric_summable (Q G V) (hV : ‖V‖<1)
    (r n) (j : ℕ→ℕ) :
    Summable (fun m=>gaussValuationTable Q G r n (j m)*V^m) := by
  by_cases hr : 6∣r
  · convert (geometric_indicator_summable V (Q^(n+1)) hV (fun m=>n+1≤j m)).sub (geometric_indicator_summable V (Q^n) hV (fun m=>n≤j m)) using 1
    funext m
    simp only [gaussValuationTable,ite_eq_left hr,sub_mul]
    simp
  · convert geometric_indicator_summable V (Q^n*G) hV (fun m=>j m=n) using 1
    funext m
    simp only [gaussValuationTable,ite_eq_right hr]
    simp

end SevenEighths.ProbePrimePower

namespace SevenEighths.ProbeEuler

open CompletedGauss ConcretePrimeRowBridge ProbePrimePower

local notation "O" => ActualEisensteinCubic.O

variable (p : O) (hp : Prime p) [(Ideal.span {p} : Ideal O).IsMaximal]
  (hg : goodLambda ∉ Ideal.span {p}) (hc : ringChar (O ⧸ Ideal.span {p}) ≠ 2)

include hc

variable (eta a X W V rho : ℂ)

theorem rowMarkedTerm_frequency_summable (hV : ‖V‖<1)
    (j e l k) : Summable (fun m=>rowMarkedTerm p hp hg eta a X W V rho j e l k m) := by
  by_cases ht : e+3*l=0
  · simp only [rowMarkedTerm,ite_eq_left ht,summable_zero]
  · simp only [rowMarkedTerm,ite_eq_right ht,rowWeightedScalar,weightedScalar]
    convert (show Summable (fun m=>positiveScalar p hp.ne_zero (actualSextic (Ideal.span {p}) hg) (e+3*l-1) k ((fun m=>j+6*m) m)*V^m) by
        simp only [positiveScalar_actual_table p hp hg hc]
        by_cases hk : k=0
        · simp only [ite_eq_left hk]
          exact gaussValuationTable_geometric_summable _ _ V hV _ (e+3*l-1) (fun m=>j+6*m)
        · simp only [ite_eq_right hk]
          convert ((gaussValuationTable_geometric_summable (Ideal.absNorm (Ideal.span {p}))
                (primeGauss p hp.ne_zero (actualSextic (Ideal.span {p}) hg^(e+3*l-1)) 1) V hV (e+3*l-1) (e+3*l-1) (fun m=>(fun m=>j+6*m) m-1)).mul_left
                ((actualSextic (Ideal.span {p}) hg (-1))⁻¹ *primeGauss p hp.ne_zero (actualSextic (Ideal.span {p}) hg) 1)).indicator {m | k=1 ∧ 1≤(fun m=>j+6*m) m} using 1
          funext m
          by_cases hm : k=1 ∧ 1≤(fun m=>j+6*m) m <;> simp [hm,mul_assoc]).mul_left (rho^k/rho^(e+3*l) *
      ((-eta*X/primeGauss p hp.ne_zero (actualSextic (Ideal.span {p}) hg) 1)^e *
        (a*X^3/ Ideal.absNorm (Ideal.span {p}))^l *
        localCubePhase (star (localGamma p hp.ne_zero hg 3))
          (actualSextic (Ideal.span {p}) hg (-1)) e l k) *W^k) using 1
    funext m
    ring

theorem rowMarkedTerm_zero_lower_edge
    (j e l k) (hj : j<6) (ht : 0<e+3*l) :
    rowMarkedTerm p hp hg eta a X W V rho j e (l+2) k 0=0 := by
  unfold rowMarkedTerm
  rw [ite_eq_right (by omega), show positiveScalar p hp.ne_zero (actualSextic (Ideal.span {p}) hg) (e + 3 * (l + 2) - 1) k (j + 6 * 0)=0 by
      rw [positiveScalar_actual_table p hp hg hc]
      split_ifs with hk hk1
      · simp only [gaussValuationTable]
        grind
      · have hz : gaussValuationTable (Ideal.absNorm (Ideal.span {p}))
            (primeGauss p hp.ne_zero (actualSextic (Ideal.span {p}) hg^(e + 3 * (l + 2) - 1)) 1) (e + 3 * (l + 2) - 1) (e + 3 * (l + 2) - 1) (j + 6 * 0 -1)=0 := by
          simp only [gaussValuationTable]
          grind
        grind
      · rfl,
    rowWeightedScalar_zero]

theorem rowMarkedFamily_hasSum (hρ : rho^6=1)
    (hV : ‖V‖<1) (hR : ‖evenRatio (Ideal.absNorm (Ideal.span {p})) a X V‖<1)
    (j e l k) (hj : j<6) (ht : 0<e+3*l) :
    HasSum (fun r=>∑' m,rowMarkedTerm p hp hg eta a X W V rho j e (l+2*r) k m)
      ((∑' m,rowMarkedTerm p hp hg eta a X W V rho j e l k m)/
        (1-evenRatio (Ideal.absNorm (Ideal.span {p})) a X V)) := by
  apply diagonal_recurrence_hasSum
  · intro r m
    rw [show l+2*(r+1)= l+2*r +2 by omega]
    unfold rowMarkedTerm
    rw [ite_eq_right (by omega),ite_eq_right (by omega),
      show e+3*(l+2*r +2)-1= e+3*(l+2*r)-1 +6 by omega,
      show j+6*(m+1)= j+6*m +6 by omega,
      positiveScalar_step_six p hp hg hc]
    have hQ := (primeNorm_ne_zero p hp)
    have hC := (localGamma_conjugate_three_sq p hp hg hc)
    have ho := (actualSextic_neg_one_sq _ hg)
    grind [rowWeightedScalar_parameters, weightedScalar_step_two, evenRatio_unit]
  · grind [rowMarkedTerm_zero_lower_edge]
  · grind [rowMarkedTerm_frequency_summable]
  · exact hR
