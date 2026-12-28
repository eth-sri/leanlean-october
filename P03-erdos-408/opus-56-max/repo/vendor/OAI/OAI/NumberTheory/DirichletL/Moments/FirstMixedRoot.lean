module

public import OAI.NumberTheory.DirichletL.Moments.FirstMixedAllowance
public import OAI.NumberTheory.DirichletL.Moments.FirstExceptionalPrefactorActual
public import OAI.NumberTheory.DirichletL.Moments.FirstPhysicalSourceFixedFamily

public section

namespace OAI

open scoped Classical

namespace SevenEighths.CenteredMomentFirstMixedRoot

open CenteredMomentFirstCanonicalAllowance CenteredMomentCanonicalFirst

local notation "O"=>HeckeFamily.O

lemma active_span_swap (C D:Ideal O):
    Ideal.span {activeConductor D C}=Ideal.span {activeConductor C D}:=by
  rw [activeConductor_span_filter,activeConductor_span_filter,
    CenteredMomentCompleteCommon.commonSupport_comm D C]
  congr 1
  apply Finset.filter_congr
  intro P hP
  simp only [CenteredMomentActive.netExponent]
  omega

lemma paired_reference_root (qL qR V C D Z bL bR EL ER:ℝ)
    (hqL:0<qL)(hqR:0<qR)(hV:0<V)(hC:0<C)(hD:0<D)(hZ:0<Z)
    (_hEL:0≤EL)(_hER:0≤ER):
    Real.sqrt (qL*(V/C)^2*Z^bL*EL *(qR*(V/D)^2*Z^bR*ER))=
      V^2/(C*D)*Real.sqrt (qL*qR)*Z^((bL+bR)/2)*Real.sqrt (EL*ER):=by
  rw [show qL*(V/C)^2*Z^bL*EL *(qR*(V/D)^2*Z^bR*ER)=
    qL*(V/C)^2*Z^bL *(qR*(V/D)^2*Z^bR) *(EL*ER) by ring,
    Real.sqrt_mul (by positivity),show Real.sqrt (qL*(V/C)^2*Z^bL *(qR*(V/D)^2*Z^bR))= V^2/(C*D)*Real.sqrt (qL*qR)*Z^((bL+bR)/2) by
        apply Real.log_injOn_pos
        · simp only [Set.mem_Ioi];positivity
        · simp only [Set.mem_Ioi];positivity
        · simp (disch := positivity) only [Real.log_sqrt,Real.log_mul,Real.log_div,
            Real.log_pow,Real.log_rpow]
          ring]
