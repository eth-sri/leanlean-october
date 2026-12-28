module

public import OAI.NumberTheory.DirichletL.Inversion.InitialCommonLists
public import OAI.NumberTheory.DirichletL.Inversion.InitialCommonRatios
public import OAI.NumberTheory.DirichletL.Inversion.InitialOverlapIdealFourier

@[expose] public noncomputable section

namespace OAI

open MeasureTheory FourierBridge ConcretePrimeRowBridge

open scoped Classical SchwartzMap

namespace SevenEighths.InverseInitialCommonProfile

open InverseMoment InverseInitialCommonLists InverseInitialOverlapFourier

variable {σ:Type*} [DecidableEq σ]

section
variable (Z : ℝ)

def slotRatio(ell:σ→ℝ)(i)(P:Ideal Eis)  := P.absNorm /Z^ ell i

omit [DecidableEq σ] in
theorem slotRatio_pos(hZ:0<Z)(ell:σ→ℝ)(i){P }(hP:Prime P) :
    0<slotRatio Z ell i P := by
  apply div_pos _ (Real.rpow_pos_of_pos hZ _)
  exact_mod_cast Nat.pos_of_ne_zero (fun h=>hP.ne_zero (Ideal.absNorm_eq_zero_iff.mp h))

end

theorem common_profile_integrable (g)
    (F)(I)(L:σ→Finset (Ideal Eis))
    (a:σ→Ideal Eis→ℂ)(Z)(ell)(A)(yj yc) :
    Integrable (fun t:ℝ=>density g (Real.log yj) t*logPhase t (Real.log yc)*
      primeMark I (fun i=>poolList F (L i))
        (fun i q=>a i q.val*logPhase (-t) (Real.log (slotRatio Z ell i q.val))) A) :=
  overlap_mode_integrable g I (fun i=>poolList F (L i)) (fun i q=>a i q.val)
    (fun i q=>Real.log (slotRatio Z ell i q.val)) A (Real.log yj) (Real.log yc)
