module

public import OAI.NumberTheory.DirichletL.Eisenstein.FixedThetaTwists

@[expose] public noncomputable section

namespace OAI

open MulChar Filter Finset Complex ActualEisensteinCubic ConcreteTraceCRT Ideal NumberField Set

open scoped Classical MatrixGroups

namespace CubicEisenstein

section

open CompletedGauss CubicKubota

section
variable (j : Fin 3)

lemma fixedConjugateCuspArray_nonzero (u) (m) (I J)
    (h:fixedConjugateCuspArray j u m I J≠0) :
    fixedCuspArrayEligible I J ∧
      (sourceCuspCoefficients j).value (fixedCuspArrayIndex u m I J)≠0 := by
  have helig:fixedCuspArrayEligible I J:=by
    by_contra he
    apply h
    simp only [fixedConjugateCuspArray,fixedCuspArray,ite_eq_right he,star_zero]
  refine ⟨helig,?_⟩
  intro hz
  apply h
  simp only [fixedConjugateCuspArray,fixedCuspArray,ite_eq_left helig,hz,zero_div,star_zero]

def sourcePhaseUnit (w u)  :=
  if j=0 then paperLambdaUnit*w^2*u else -(w^2*u*paperLambdaUnit⁻¹)

def sourcePhaseExponent (m)  :=
  if j=0 then m+1 else m-1

end

lemma paperLambdaQuotient_succ (u:Eisˣ) (m) (n b) :
    paperLambdaQuotient (u.val*lambda^(m+1) *n*b^3)=
      (paperLambdaUnit⁻¹:Eisˣ).val*u.val*lambda^m*n*b^3 := by
  have hp:ramifiedTraceLambda*(paperLambdaUnit⁻¹.val*u.val*lambda^m*n*b^3)=
      u.val*lambda^(m+1) *n*b^3 := by
    change paperLambda*(paperLambdaUnit⁻¹.val*u.val*lambda^m*n*b^3)=_
    rw [paperLambda_eq,pow_succ]
    have hi:(paperLambdaUnit:Eis)*(paperLambdaUnit⁻¹:Eisˣ)=1:=by simp
    grind
  apply mul_left_cancel₀ (show ramifiedTraceLambda≠0 by
      intro hz
      have he:=ramifiedEmbedding_traceLambda
      rw [hz,map_zero] at he
      exact eisLam_ne_zero he.symm)
  rw [paperLambdaQuotient_mul _ ⟨_,hp.symm⟩,hp]

theorem sourceCuspPhaseNumerator_columns (j) (w u)
    (m) (I J) (helig:fixedCuspArrayEligible I J)
    (h:(sourceCuspCoefficients j).value (fixedCuspArrayIndex u m I J)≠0) :
    sourceCuspPhaseNumerator j w.val (fixedCuspArrayIndex u m I J)=
      (sourcePhaseUnit j w u).val*lambda^ sourcePhaseExponent j m *
        (primaryGenerator I* primaryGenerator J ^3) := by
  by_cases hj:j=0
  · subst j
    simp only [sourceCuspPhaseNumerator,sourcePhaseUnit,sourcePhaseExponent,ite_true,
      fixedCuspArrayIndex,Units.val_mul,Units.val_pow_eq_pow_val]
    change paperLambda*w.val^2*(u.val*lambda^m *primaryGenerator I* primaryGenerator J ^3)=_
    rw [paperLambda_eq,pow_succ]
    ring
  · have hm:=show 0<m by
      apply Nat.pos_of_ne_zero
      intro hm
      have hd:=(show lambda∣ramifiedTraceLambda by
          change lambda∣paperLambda
          rw [paperLambda_eq]
          simp).trans (sourceCuspCoefficients_ramified_divisibility j hj _ h)
      simp only [fixedCuspArrayIndex,hm,pow_zero,mul_one] at hd
      have hu:IsCoprime lambda u:=⟨0, ↑u⁻¹,by simp⟩
      exact residue_lambda_prime.not_isUnit (((hu.mul_right (coprime_of_dvd_sub_one lambda _
            ((dvd_pow_self lambda (by decide)).trans (primaryGenerator_spec I helig.2.1).2))).mul_right (coprime_of_dvd_sub_one lambda _
            ((dvd_pow_self lambda (by decide)).trans (primaryGenerator_spec J helig.2.2).2)).pow_right).isUnit_of_dvd hd)
    cases m with
    | zero => omega
    | succ m =>
      simp only [sourceCuspPhaseNumerator,sourcePhaseUnit,sourcePhaseExponent,ite_eq_right hj,
        fixedCuspArrayIndex,Nat.succ_sub_succ_eq_sub,Nat.sub_zero,Units.val_neg,Units.val_mul,
        Units.val_pow_eq_pow_val]
      rw [paperLambdaQuotient_succ]
      ring

end

open CompletedGauss LocalReflectionBrackets ShortDraftCusp

namespace FixedCuspShape

variable {H:SL(2,Eis)} (s:FixedCuspShape H)

def phaseUpperUnit  := s.upper_unit.unit

lemma phaseUpperUnit_val : s.phaseUpperUnit =s.upper 0 0 := s.upper_unit.unit_spec

def modelDualNumerator (u) (m) (I J)  :=
  sourceCuspPhaseNumerator s.index (s.upper 0 0) (fixedCuspArrayIndex u m I J)

theorem model_array_brackets {ι } [Fintype ι]
    (P:ι→Ideal Eis) [∀i,(P i).IsMaximal] (hg:∀i,lambda∉P i) (j)
    (c0) (hc0:c0≠0) (d U) (u) (m) (I J) :
    s.amplitude u m I J*A4BadPhase c0 hc0 d U (s.modelDualNumerator u m I J) *
      ∏i,bracket (actualSextic (P i) (hg i)) (j i)
        (Ideal.Quotient.mk (P i) (s.modelDualNumerator u m I J)) =
    ramifiedBranchPhase P hg j (sourcePhaseUnit s.index s.phaseUpperUnit u)
      (sourcePhaseExponent s.index m)*
      ∑e:ι→Fin 3,
        fixedCuspArrayWithPhase s.index u
          (s.reflectionStaticPhase c0 hc0 (Ideal.Quotient.mk _ (-d*U)) (s.modelDualNumerator u) u) m I J*
        reflectedBranch P hg j e (primaryGenerator I) (primaryGenerator J) := by
  let φ:=s.reflectionStaticPhase c0 hc0 (Ideal.Quotient.mk _ (-d*U)) (s.modelDualNumerator u) u
  have hbr:=show fixedConjugateCuspArray s.index u m I J* ∏i,bracket (actualSextic (P i) (hg i)) (j i) (Ideal.Quotient.mk (P i) (sourceCuspPhaseNumerator s.index s.phaseUpperUnit.val (fixedCuspArrayIndex u m I J))) = fixedConjugateCuspArray s.index u m I J* ramifiedBranchPhase P hg j (sourcePhaseUnit s.index s.phaseUpperUnit u) (sourcePhaseExponent s.index m)* ∑e:ι→Fin 3,reflectedBranch P hg j e (primaryGenerator I) (primaryGenerator J) by
      by_cases hz:fixedConjugateCuspArray s.index u m I J=0
      · grind
      · obtain ⟨he,hh⟩:=fixedConjugateCuspArray_nonzero s.index u m I J hz
        rw [sourceCuspPhaseNumerator_columns s.index s.phaseUpperUnit u m I J he hh,
          ramified_bracket_full_expansion]
        ring
  rw [s.phaseUpperUnit_val] at hbr
  change fixedConjugateCuspArray s.index u m I J*
    ∏i,bracket (actualSextic (P i) (hg i)) (j i) (Ideal.Quotient.mk (P i) (s.modelDualNumerator u m I J)) =_ at hbr
  rw [←show φ m I J*fixedConjugateCuspArray s.index u m I J= s.amplitude u m I J*A4BadPhase c0 hc0 d U (s.modelDualNumerator u m I J) by
      rw [A4BadPhase_as_fixed_residue]
      exact s.fixedCuspArrayWithPhase_reflectionStaticPhase c0 hc0 _ _ u m I J]
  calc
    _=φ m I J*(fixedConjugateCuspArray s.index u m I J*
      ∏i,bracket (actualSextic (P i) (hg i)) (j i) (Ideal.Quotient.mk (P i) (s.modelDualNumerator u m I J))) := by ring
    _=φ m I J*(fixedConjugateCuspArray s.index u m I J*
      ramifiedBranchPhase P hg j (sourcePhaseUnit s.index s.phaseUpperUnit u)
        (sourcePhaseExponent s.index m)*
        ∑e:ι→Fin 3,reflectedBranch P hg j e (primaryGenerator I) (primaryGenerator J)) := by grind
    _=_ := by
      simp only [fixedCuspArrayWithPhase]
      rw [←Finset.mul_sum]
      ring

end FixedCuspShape

namespace ControlledStratumArithmetic

variable {ι:Type*} [Fintype ι] {p:ι→Eis} {N a0 c0:Eis} {mode:Bool}

noncomputable local instance coefficientField (P:Ideal Eis) [P.IsMaximal] : Field (Eis⧸P) :=
  Ideal.Quotient.field P

noncomputable local instance coefficientFintype (P:Ideal Eis) [P.IsMaximal] : Fintype (Eis⧸P) :=
  Fintype.ofFinite _

def activePhase (D:ControlledStratumArithmetic p N a0 c0 mode)
    [∀i,(Ideal.span {p i}).IsMaximal]
    (hp:∀i,p i≠0) (hg:∀i,lambda∉Ideal.span {p i}) (j:ι→ℕ)  :=
  ∏i,((actualSextic (Ideal.span {p i}) (hg i))⁻¹ ^2) (D.sigma i)*
    phase (actualSextic (Ideal.span {p i}) (hg i)) (quotientTrace (p i) (hp i)) (j i) (D.epsilon i)

lemma bracketProduct_eq (D:ControlledStratumArithmetic p N a0 c0 mode)
    [∀i,(Ideal.span {p i}).IsMaximal]
    (hp:∀i,p i≠0) (hg:∀i,lambda∉Ideal.span {p i}) (j:ι→ℕ) (x) :
    D.bracketProduct hp hg j x=D.activePhase hp hg j*
      ∏i,bracket (actualSextic (Ideal.span {p i}) (hg i)) (j i) (Ideal.Quotient.mk _ x) := Finset.prod_mul_distrib

variable (D : ControlledStratumArithmetic p N a0 c0 mode) [∀i,(Ideal.span {p i}).IsMaximal] (s : FixedCuspShape (fixedCusp a0 c0 mode)) (hp : ∀i,p i≠0)

def modelRowPhase (hg:∀i,lambda∉Ideal.span {p i}) (j) (u) (m)  :=
  star D.fixedFactor*D.activePhase hp hg j*
    ramifiedBranchPhase (fun i=>Ideal.span {p i}) hg j
      (sourcePhaseUnit s.index s.phaseUpperUnit u) (sourcePhaseExponent s.index m)

theorem model_coefficient (hc0:c0≠0) (hg:∀i,lambda∉Ideal.span {p i}) (j)
    (u) (m) (I J) :
    s.amplitude u m I J*
      (star D.fixedFactor*A4BadPhase c0 hc0 (D.matrix (fun _=>1) 1 1) D.U (s.modelDualNumerator u m I J))*
      D.bracketProduct hp hg j (s.modelDualNumerator u m I J)=
    D.modelRowPhase s hp hg j u m*
      ∑e:ι→Fin 3,
        fixedCuspArrayWithPhase s.index u
          (s.reflectionStaticPhase c0 hc0 (Ideal.Quotient.mk _ (- D.matrix (fun _=>1) 1 1 *D.U))
            (s.modelDualNumerator u) u) m I J*
        reflectedBranch (fun i=>Ideal.span {p i}) hg j e (primaryGenerator I) (primaryGenerator J) := by
  rw [D.bracketProduct_eq]
  have he:=s.model_array_brackets (fun i=>Ideal.span {p i}) hg j c0 hc0
    (D.matrix (fun _=>1) 1 1) D.U u m I J
  calc
    _= star D.fixedFactor*D.activePhase hp hg j *
      (s.amplitude u m I J*A4BadPhase c0 hc0 (D.matrix (fun _=>1) 1 1) D.U (s.modelDualNumerator u m I J) *
        ∏i,bracket (actualSextic (Ideal.span {p i}) (hg i)) (j i)
          (Ideal.Quotient.mk _ (s.modelDualNumerator u m I J))) := by ring
    _=_ := by rw [he];dsimp only [modelRowPhase];ring
