module

public import OAI.NumberTheory.DirichletL.Detector.HighRowsTail
public import OAI.NumberTheory.DirichletL.Detector.HighRowsZero

@[expose] public noncomputable section

namespace OAI.SevenEighths.ProbeEuler

open CompletedGauss ConcretePrimeRowBridge

local notation "O" => ActualEisensteinCubic.O

variable (p : O) (hp : Prime p) [(Ideal.span {p}:Ideal O).IsMaximal]
  (hg : goodLambda∉Ideal.span {p}) (hc : ringChar (O ⧸ Ideal.span {p})≠2)

section
variable (eta a X W V rho : ℂ)

def rowBaseFinite (j e l)  :=
  ∑ k : Fin 2,
    (rowMarkedTerm p hp hg eta a X W V rho j e l k.val 0+
     rowMarkedTerm p hp hg eta a X W V rho j e l k.val 1+
     rowMarkedTerm p hp hg eta a X W V rho j e l k.val 2/(1-V))

def rowClosedMarked (j)  :=
  (rowBaseFinite p hp hg eta a X W V rho j 0 2+
   rowBaseFinite p hp hg eta a X W V rho j 1 0+
   rowBaseFinite p hp hg eta a X W V rho j 0 1+
   rowBaseFinite p hp hg eta a X W V rho j 1 1)/
    (1-evenRatio (Ideal.absNorm (Ideal.span {p})) a X V)

include hc in
theorem rowMarkedSeries_eq_closed (hρ : rho^6=1)
    (hV : ‖V‖<1) (hR : ‖evenRatio (Ideal.absNorm (Ideal.span {p})) a X V‖<1)
    (j) (hj : j<6) :
    rowMarkedSeries p hp hg eta a X W V rho j=rowClosedMarked p hp hg eta a X W V rho j := by
  rw [show rowMarkedSeries p hp hg eta a X W V rho j= (rowInner p hp hg eta a X W V rho j 0 2+ rowInner p hp hg eta a X W V rho j 1 0+ rowInner p hp hg eta a X W V rho j 0 1+ rowInner p hp hg eta a X W V rho j 1 1)/ (1-evenRatio (Ideal.absNorm (Ideal.span {p})) a X V) by
      have h02 := rowInner_family_hasSum p hp hg hc eta a X W V rho hρ hV hR j 0 2 hj (by omega)
      have h01 := rowInner_family_hasSum p hp hg hc eta a X W V rho hρ hV hR j 0 1 hj (by omega)
      have h11 := rowInner_family_hasSum p hp hg hc eta a X W V rho hρ hV hR j 1 1 hj (by omega)
      have ho0 : HasSum (fun r=>rowInner p hp hg eta a X W V rho j 0 (2*r+1))
          (rowInner p hp hg eta a X W V rho j 0 1/(1-evenRatio (Ideal.absNorm (Ideal.span {p})) a X V)) := by
        simpa only [Nat.add_comm 1] using h01
      have ho1 : HasSum (fun r=>rowInner p hp hg eta a X W V rho j 1 (2*r+1))
          (rowInner p hp hg eta a X W V rho j 1 1/(1-evenRatio (Ideal.absNorm (Ideal.span {p})) a X V)) := by
        simpa only [Nat.add_comm 1] using h11
      unfold rowMarkedSeries
      simp only [Fin.sum_univ_two,Fin.val_zero,Fin.val_one]
      rw [((show HasSum (fun r=>rowInner p hp hg eta a X W V rho j 0 (2*r)) (rowInner p hp hg eta a X W V rho j 0 2/(1-evenRatio (Ideal.absNorm (Ideal.span {p})) a X V)) by
          simpa  using (show HasSum (fun r=>rowInner p hp hg eta a X W V rho j 0 (2*(r+1))) (rowInner p hp hg eta a X W V rho j 0 2/(1-evenRatio (Ideal.absNorm (Ideal.span {p})) a X V)) by
                  convert h02 using 1
                  funext r
                  congr 1
                  omega).sum_range_add (f:=fun r=>rowInner p hp hg eta a X W V rho j 0 (2*r)) (k:=1)).even_add_odd ho0).tsum_eq,((show HasSum (fun r=>rowInner p hp hg eta a X W V rho j 1 (2*r)) (rowInner p hp hg eta a X W V rho j 1 0/(1-evenRatio (Ideal.absNorm (Ideal.span {p})) a X V)) by simpa  using rowInner_family_hasSum p hp hg hc eta a X W V rho hρ hV hR j 1 0 hj (by omega)).even_add_odd ho1).tsum_eq]
      ring]
  unfold rowClosedMarked rowBaseFinite
  rw [rowInner_base_rational p hp hg hc eta a X W V rho hV j 0 2 (by omega) (by omega),
    rowInner_base_rational p hp hg hc eta a X W V rho hV j 1 0 (by omega) (by omega),
    rowInner_base_rational p hp hg hc eta a X W V rho hV j 0 1 (by omega) (by omega),
    rowInner_base_rational p hp hg hc eta a X W V rho hV j 1 1 (by omega) (by omega)]

end

variable (eta a rho x w z : ℂ)

def sourceRowSeries (j)  :=
  ∑ e : Fin 2,∑' l,∑' k,∑' m,sourceRowTerm p hp hg eta a rho x w z j e.val l k m

include hc in

theorem sourceRowSeries_eq_closed (hρ : rho^6=1)
    (hV : ‖coordV (Ideal.absNorm (Ideal.span {p})) z‖<1)
    (hR : ‖evenRatio (Ideal.absNorm (Ideal.span {p})) a
      (Ideal.absNorm (Ideal.span {p}) ^(-x)) (coordV (Ideal.absNorm (Ideal.span {p})) z)‖<1)
    (hW : ‖rho*(Ideal.absNorm (Ideal.span {p}) ^(-w))‖<1) (j) (hj : j<6) :
    sourceRowSeries p hp hg eta a rho x w z j=
      1/(1-coordV (Ideal.absNorm (Ideal.span {p})) z)+
      (if j=0 then rho* Ideal.absNorm (Ideal.span {p}) ^(-w) /
        (1-rho* Ideal.absNorm (Ideal.span {p}) ^(-w)) else 0)+
      rowClosedMarked p hp hg eta a (Ideal.absNorm (Ideal.span {p}) ^(-x))
        (Ideal.absNorm (Ideal.span {p}) ^(-w)) (coordV (Ideal.absNorm (Ideal.span {p})) z) rho j := by
  let X : ℂ := Ideal.absNorm (Ideal.span {p}) ^(-x)
  let W : ℂ := Ideal.absNorm (Ideal.span {p}) ^(-w)
  let V : ℂ := coordV (Ideal.absNorm (Ideal.span {p})) z
  let Z0 := 1/(1-V)+ if j=0 then rho*W/(1-rho*W) else 0
  have he0 (l : ℕ) : ∑' k,∑' m,sourceRowTerm p hp hg eta a rho x w z j 0 l k m =
      rowInner p hp hg eta a X W V rho j 0 l+ if l=0 then Z0 else 0 := by
    by_cases hl : l=0
    · subst l
      simp only [sourceRowTerm_zero,rowInner_zero,ite_true,zero_add]
      exact show ∑' k,∑' m,rowZeroIndexTerm p (actualSextic (Ideal.span {p}) hg) (rho*W) V j k m = 1/(1-V)+ if j=0 then rho*W /(1- rho*W) else 0 by
          by_cases hj : j=0
          · subst j
            simp only [rowZeroIndexTerm,zero_add,ite_true]
            exact zeroIndexSeries_eq p hp (actualSextic (Ideal.span {p}) hg) (rho*W) V hW hV
          · rw [ite_eq_right hj,add_zero, tsum_eq_single 0]
            · exact (show HasSum (fun m=>rowZeroIndexTerm p (actualSextic (Ideal.span {p}) hg) (rho*W) V j 0 m) (1/(1-V)) by
                simpa only [rowZeroIndexTerm,ite_true,pow_zero,one_mul,one_div] using
                  hasSum_geometric_of_norm_lt_one hV).tsum_eq
            · intro k hk
              simp only [rowZeroIndex_pos_ramified p hp (actualSextic (Ideal.span {p}) hg) (rho*W) V j k _ hj hk,tsum_zero]
    · rw [ite_eq_right hl,add_zero]
      apply tsum_congr
      intro k
      apply tsum_congr
      intro m
      exact sourceRowTerm_pos p hp hg eta a rho x w z j 0 l k m (by omega)
  have he1 (l : ℕ) : ∑' k,∑' m,sourceRowTerm p hp hg eta a rho x w z j 1 l k m =
      rowInner p hp hg eta a X W V rho j 1 l := by
    apply tsum_congr
    intro k
    apply tsum_congr
    intro m
    exact sourceRowTerm_pos p hp hg eta a rho x w z j 1 l k m (by omega)
  have hc' := rowMarkedSeries_eq_closed p hp hg hc eta a X W V rho hρ hV hR j hj
  unfold rowMarkedSeries at hc'
  simp only [Fin.sum_univ_two,Fin.val_zero,Fin.val_one] at hc'
  unfold sourceRowSeries
  simp only [Fin.sum_univ_two,Fin.val_zero,Fin.val_one,he0,he1]
  rw [(show Summable (fun l=>rowInner p hp hg eta a X W V rho j 0 l) by
      have h02 := rowInner_family_hasSum p hp hg hc eta a X W V rho hρ hV hR j 0 2 hj (by omega)
      have h01 := rowInner_family_hasSum p hp hg hc eta a X W V rho hρ hV hR j 0 1 hj (by omega)
      have he := (show HasSum (fun r=>rowInner p hp hg eta a X W V rho j 0 (2*(r+1))) (rowInner p hp hg eta a X W V rho j 0 2/(1-evenRatio (Ideal.absNorm (Ideal.span {p})) a X V)) by grind).sum_range_add (f:=fun r=>rowInner p hp hg eta a X W V rho j 0 (2*r)) (k:=1)
      exact (he.even_add_odd (show HasSum (fun r=>rowInner p hp hg eta a X W V rho j 0 (2*r+1)) (rowInner p hp hg eta a X W V rho j 0 1/(1-evenRatio (Ideal.absNorm (Ideal.span {p})) a X V)) by grind)).summable).tsum_add (hasSum_ite_eq 0 Z0).summable,tsum_ite_eq]
  grind
