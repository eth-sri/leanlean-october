module

public import OAI.NumberTheory.DirichletL.Detector.HighRowsSummability

@[expose] public noncomputable section

namespace OAI.SevenEighths.ProbeEuler

open ConcretePrimeRowBridge

local notation "O" => ActualEisensteinCubic.O

variable (p : O) (hp : Prime p) [(Ideal.span {p}:Ideal O).IsMaximal]
  (hg : goodLambda∉Ideal.span {p}) (hc : ringChar (O ⧸ Ideal.span {p})≠2)

variable (eta a X W V rho : ℂ)

section
variable (j : ℕ)

def rowInner (e l)  :=
  ∑' k, ∑' m,rowMarkedTerm p hp hg eta a X W V rho j e l k m

def rowMarkedSeries  :=
  ∑ e : Fin 2, ∑' l,rowInner p hp hg eta a X W V rho j e.val l

lemma rowInner_two (e l) :
    rowInner p hp hg eta a X W V rho j e l=
      ∑' m,rowMarkedTerm p hp hg eta a X W V rho j e l 0 m +
      ∑' m,rowMarkedTerm p hp hg eta a X W V rho j e l 1 m := by
  apply tsum_two_of_rest_zero
  intro k
  simp only [rowMarkedTerm_higher_outer,tsum_zero]

@[simp] lemma rowInner_zero :
    rowInner p hp hg eta a X W V rho j 0 0=0 := by
  simp only [rowInner,rowMarkedTerm,mul_zero,add_zero,ite_true,tsum_zero]

end

include hc in
theorem rowInner_family_hasSum (hρ : rho^6=1)
    (hV : ‖V‖<1) (hR : ‖evenRatio (Ideal.absNorm (Ideal.span {p})) a X V‖<1)
    (j e l) (hj : j<6) (ht : 0<e+3*l) :
    HasSum (fun r=>rowInner p hp hg eta a X W V rho j e (l+2*r))
      (rowInner p hp hg eta a X W V rho j e l/(1-evenRatio (Ideal.absNorm (Ideal.span {p})) a X V)) := by
  convert (rowMarkedFamily_hasSum p hp hg hc eta a X W V rho hρ hV hR j e l 0 hj ht).add (rowMarkedFamily_hasSum p hp hg hc eta a X W V rho hρ hV hR j e l 1 hj ht) using 1
  · grind [rowInner_two]
  · rw [rowInner_two,add_div]
