module

public import OAI.NumberTheory.DirichletL.Cusp.StaticReflectionPhases

@[expose] public noncomputable section

namespace OAI
open scoped Topology Classical
open ActualEisensteinCubic ConcreteTraceCRT
open scoped LSeries.notation ArithmeticFunction.Moebius
open Ideal
open scoped ContDiff

namespace CubicEisenstein

section
open scoped MatrixGroups
open CompletedGauss CubicKubota CubicJacobiGlobal ShortDraftCusp ShortDraftCRT
open LocalReflectionBrackets

namespace ControlledStratumArithmetic
variable {ι:Type*} [Fintype ι] {p:ι→Eis} {N a0 c0:Eis} {mode:Bool}

def fixedCusp (a0 c0:Eis) (mode:Bool) : SL(2,Eis) :=
  if mode then lowerCuspMatrix c0 else A3WeylCusp a0

variable (D:ControlledStratumArithmetic p N a0 c0 mode)

section
variable (hN:(9:Eis)*c0∣N) (hr:lambda^2∣(∏i,p i)-1)
  (hbase:if mode then lambda^2∣a0-1 else lambda^2∣c0-1) (v:∀i,(Eis⧸⟮p i⟯)ˣ)
include hN hr hbase

lemma relative :
    D.matrix v*(fixedCusp a0 c0 mode)⁻¹∈levelThree := by
  have h3N :=(show (3:Eis)∣9 from ⟨3,by norm_num⟩).trans
    <| dvd_mul_right 9 c0 |>.trans hN
  cases mode
  · exact D.unramified_relative h3N hr hbase a0 (by simp) v
  · exact D.ramified_relative h3N hr hbase c0 (by simp) v

def relativeGamma : levelThree :=
  ⟨D.matrix v*(fixedCusp a0 c0 mode)⁻¹,D.relative hN hr hbase v⟩

lemma relativeGamma_mul :
    (D.relativeGamma hN hr hbase v:SL(2,Eis))*fixedCusp a0 c0 mode=D.matrix v := by
  apply inv_mul_cancel_right

end

def fixedFactor : ℂ :=
  if mode then
    eisEmbedding <| symbol (-c0) (D.matrix (fun _=>1) 0 0-c0*D.matrix (fun _=>1) 0 1)*
      symbol 1 (D.matrix (fun _=>1) 0 0)
  else eisEmbedding <| symbol (D.matrix (fun _=>1) 0 0) c0

section
variable (hN:(9:Eis)*c0∣N) (hr:lambda^2∣(∏i,p i)-1)
  (hbase:if mode then lambda^2∣a0-1 else lambda^2∣c0-1)
include hN hr hbase

theorem relative_character (v:∀i,(Eis⧸⟮p i⟯)ˣ) :
    complexCharacter (D.relativeGamma hN hr hbase v)=
      D.fixedFactor*eisEmbedding (symbol (D.matrix v 0 0) <| ∏i,p i) := by
  cases mode
  · exact D.unramified_character hN hr hbase a0 (by simp) v
  · exact D.ramified_character hN hr hbase c0 1 (by simp) (by simp) v

theorem fixedFactor_norm : ‖D.fixedFactor‖=1 := by
  have h3N :=(show (3:Eis)∣9 from ⟨3,by norm_num⟩).trans
    <| dvd_mul_right 9 c0 |>.trans hN
  cases mode
  · exact norm_A3_unramified_fixed_factor _ _ _ _ _ (D.determinant fun _=>1) hbase
  · apply norm_A3_ramified_fixed_factor _ _ 1 (∏i,p i) _ c0
    · simpa only [one_mul] using D.determinant fun _=>1
    · apply D.numerator_primary <;> assumption
    · exact A3_ramified_relative_primary (D.matrix fun _=>1) c0
        <| D.ramified_relative h3N hr hbase c0 (by simp) fun _=>1

end

noncomputable def bracketProduct [MaximalSpans p]
    (hp:∀i,p i≠0) (hg:∀i,lambda∉⟮p i⟯) (j:ι→ℕ) (x:Eis) : ℂ := by
  letI (i:ι):Field <| Eis⧸⟮p i⟯:=Ideal.Quotient.field _
  letI (i:ι):Fintype <| Eis⧸⟮p i⟯:=Fintype.ofFinite _
  exact ∏i,(((actualSextic ⟮p i⟯ <| hg i)⁻¹)^2) (D.sigma i)*
    phase (actualSextic ⟮p i⟯ <| hg i) (quotientTrace (p i) <| hp i) (j i) (D.epsilon i)*
    bracket (actualSextic ⟮p i⟯ <| hg i) (j i) (Ideal.Quotient.mk _ x)

end ControlledStratumArithmetic

end

section
open scoped MatrixGroups
open CompletedGauss CubicKubota CubicJacobiGlobal ShortDraftCusp ShortDraftCRT
open LocalReflectionBrackets

namespace ControlledStratumArithmetic
variable {ι:Type*} [Fintype ι] {p:ι→Eis} {N a0 c0:Eis} {mode:Bool}

variable (D:ControlledStratumArithmetic p N a0 c0 mode) (hN:(9:Eis)*c0∣N)
  (hr:lambda^2∣(∏i,p i)-1) (hbase:if mode then lambda^2∣a0-1 else lambda^2∣c0-1)

section
variable (v:∀i,(Eis⧸⟮p i⟯)ˣ)

def sourceGamma : levelTwo :=
  sourceLevelInclusion <| D.relativeGamma hN hr hbase v

lemma sourceGamma_mul :
    (D.sourceGamma hN hr hbase v:SL(2,Eis))*fixedCusp a0 c0 mode=D.matrix v :=
  D.relativeGamma_mul hN hr hbase v

lemma sourceGamma_character :
    levelTwoComplexCharacter (D.sourceGamma hN hr hbase v)=
      complexCharacter (D.relativeGamma hN hr hbase v) :=
  sourceLevelInclusion_character _

end

variable (s:FixedCuspShape <| fixedCusp a0 c0 mode) (hp:∀i,p i≠0) (hc0:c0≠0)
  (v:∀i,(Eis⧸⟮p i⟯)ˣ)

def datum : SourceCuspDatum :=
  s.datum (D.sourceGamma hN hr hbase v) <| by
    rw [D.sourceGamma_mul,D.denominator]
    exact mul_ne_zero hc0 <| Finset.prod_ne_zero_iff.mpr fun i _=>hp i

lemma datum_point :
    (D.datum hN hr hbase s hp hc0 v).point=eisEmbedding a0/eisEmbedding c0+
      eisLam^2*∑i,eisEmbedding (D.lift v i)/eisEmbedding (p i) := by
  rw [datum,s.datum_point,D.sourceGamma_mul,D.numerator,D.denominator]
  simpa only [ramifiedEmbedding_traceLambda] using
    finiteCrossNumerator_fraction a0 c0 ramifiedTraceLambda p (D.lift v) hc0 hp

end ControlledStratumArithmetic

end

section
open scoped MatrixGroups
open CompletedGauss ShortDraftCusp

structure FixedFourierGeometry (c:Eis) (h:Eis⧸⟮c⟯) where
  a0 : Eis
  c0 : Eis
  denominator_ne_zero : c0≠0
  denominator_dvd : c0∣c
  coprime : IsCoprime a0 c0
  point : eisEmbedding a0/eisEmbedding c0=thetaFourierTranslation c h
  mode : Bool
  primary : if mode then lambda^2∣a0-1 else lambda^2∣c0-1
  shape : FixedCuspShape <| ControlledStratumArithmetic.fixedCusp a0 c0 mode

variable (c:Eis) (hc:c≠0) (h:Eis⧸⟮c⟯)
include hc

lemma exists_fixedFourierGeometry :
    Nonempty <| FixedFourierGeometry c h := by
  obtain ⟨a0,c0,hc0,hdiv,hcop,hpoint,ha,hcp⟩:=
    ShortDraftCRT.exists_normalized_rational_cusp (-3*Quotient.out h) c hc
  have hp:eisEmbedding a0/eisEmbedding c0=thetaFourierTranslation c h := by
    rw [hpoint,thetaFourierTranslation,TraceLambdaPhase.eisLam_sq]
    simp only [map_mul,map_neg,map_ofNat]
  by_cases hl:lambda∣c0
  · obtain ⟨s⟩:=exists_fixedCuspShape <| ControlledStratumArithmetic.fixedCusp a0 c0 true
    exact ⟨⟨a0,c0,hc0,hdiv,hcop,hp,true,ha hl,s⟩⟩
  · obtain ⟨s⟩:=exists_fixedCuspShape <| ControlledStratumArithmetic.fixedCusp a0 c0 false
    exact ⟨⟨a0,c0,hc0,hdiv,hcop,hp,false,hcp hl,s⟩⟩

def fixedFourierGeometry :
    FixedFourierGeometry c h := Classical.choice <| exists_fixedFourierGeometry c hc h

end

end CubicEisenstein

namespace CanonicalRowCompletion

section
open CompletedGauss
open CubicEisenstein hiding summand

lemma summand_mul_fixed_twist (φ χ:Eis→*ℂ) (W:ℝ→ℂ) (X:ℝ) (I J:EisIdeal) :
    summand (φ*χ) W X I J=
      φ (primaryGenerator I*primaryGenerator J^3)*summand χ W X I J := by
  have he (η:Eis→*ℂ) : cubeWeight η J=
      star (FiniteGaussPhase.angularFactor <| primaryGenerator J)^3*
        η (primaryGenerator J)^3/(Ideal.absNorm J:ℂ):=rfl
  rw [summand,summand,he,he]
  simp only [columnWeight,MonoidHom.mul_apply,map_mul,map_pow,mul_pow]
  ring

end

end CanonicalRowCompletion
open Finset

namespace CubicEisenstein
open CompletedGauss

lemma fixedThetaTwist_mul (φ χ:Eis→*ℂ) (n:Eis) :
    fixedThetaTwist (φ*χ) n=fixedThetaTwist φ n*χ n := by
  by_cases hn:lambda^2∣n-1
  · rw [fixedThetaTwist_primary _ n hn,fixedThetaTwist_primary _ n hn,MonoidHom.mul_apply]
    ring
  · rw [fixedThetaTwist_not_primary _ n hn,fixedThetaTwist_not_primary _ n hn,zero_mul]

variable (c:Eis) (hc:c≠0) [Fintype <| Eis⧸⟮c⟯] (φ:Eis→*ℂ) (hφ:∀n,‖φ n‖≤1)
  (h:Eis⧸⟮c⟯)

def fixedThetaRowCoeff : ℂ :=
  finiteAdditiveFourierCoeff (quotientTrace c hc) (fixedThetaQuotient φ c) h

include hφ in
lemma fixedThetaRowCoeff_norm :
    ‖fixedThetaRowCoeff c hc φ h‖≤1 :=
  finiteAdditiveFourierCoeff_norm _ _ (fixedThetaQuotient_norm_le_one φ hφ c) h

end CubicEisenstein

namespace CompletedGauss

section
open CanonicalQuadraticSieve ConcretePrimeRowBridge

section
variable (K:EisIdeal) (hK:Admissible K)
include hK

lemma admissiblePrimeGood (P:PrimeIndex K) : lambda∉P.val :=
  hK.2.2 P.val (Multiset.mem_toFinset.mp P.property) |>.1

theorem quadraticRow_eq_primeIndex (x:Eis) :
    quadraticRow K x=finiteSexticRow (fun P:PrimeIndex K=>P.val)
      (admissiblePrimeGood K hK) (fun _=>3) x := by
  have hs:∀I∈({K}:EisIdeals),Admissible I:=by
    intro I hI
    simpa only [Finset.mem_singleton.mp hI] using hK
  have heq:primePool ({K}:EisIdeals)=primeSupport K:=by
    simp [primePool,primeSupport]
  let e:primePool ({K}:EisIdeals)≃PrimeIndex K:={
    toFun:=fun P=>⟨P.val,heq ▸ P.property⟩
    invFun:=fun P=>⟨P.val,heq.symm ▸ P.property⟩
    left_inv:=fun _=>rfl
    right_inv:=fun _=>rfl }
  rw [quadraticRow_eq_pool {K} hs K (Finset.mem_singleton_self K) x,
    idealSupport_singleton_univ]
  simp only [QuadraticInitialBound.quadraticRow,finiteSquarefreeRow,Finset.prod_pow,
    finiteSexticRow,MulChar.pow_apply' _ (by decide : (3:ℕ)≠0)]
  congr 1
  exact Fintype.prod_equiv e _ _ fun P=>rfl

end

theorem completedLocalExponent_residual (I F Q:EisIdeal) (hFQ:F∣Q)
    (P:PrimeIndex <| rowResidualPart I Q) : completedLocalExponent I F P.val=1 := by
  have h:=rowResidualPart_prime_exponent I Q P.val <| Multiset.mem_toFinset.mp P.property
  have hnot:¬P.val∣F:=fun hd=>h.2.2 <| hd.trans hFQ
  simp only [completedLocalExponent,h.2.1,ite_eq_right hnot,mul_zero,add_zero,Nat.reduceMod]

end

end CompletedGauss

namespace CompletedGauss.FreeReflection

section
open CubicEisenstein CanonicalQuadraticSieve

section
variable (I Q Q0:EisIdeal)

def pool : EisIdeals :=
  completedReflectionPool I Q |>.filter fun P=>¬Q0≤P

lemma pool_subset : pool I Q Q0⊆completedReflectionPool I Q :=
  Finset.filter_subset _ _

section
variable (P:pool I Q Q0)

lemma pool_maximal : P.val.IsMaximal :=
  completedReflectionPool_maximal I Q ⟨P.val,pool_subset I Q Q0 P.property⟩

lemma pool_good : lambda∉P.val :=
  completedReflectionPool_good I Q ⟨P.val,pool_subset I Q Q0 P.property⟩

lemma pool_odd : ringChar (Eis⧸P.val)≠2 :=
  completedReflectionPool_odd I Q ⟨P.val,pool_subset I Q Q0 P.property⟩

end

lemma pool_divides (hI:I≠0) (hQ:Q≠0) (P:pool I Q Q0) : P.val∣I*Q :=
  completedReflectionPool_divides I Q hI hQ ⟨P.val,pool_subset I Q Q0 P.property⟩

variable (P:pool I Q Q0)

lemma pool_nonresidual : ¬P.val∣rowResidualPart I Q :=
  completedReflectionPool_nonresidual I Q ⟨P.val,pool_subset I Q Q0 P.property⟩

lemma pool_free : ¬Q0≤P.val :=
  Finset.mem_filter.mp P.property |>.2

end

lemma pool_eq_on_fiber (I J Q Q0:EisIdeal) (hI:I≠0) (hJ:J≠0) (hQ:Q≠0)
    (hA:rowPowerfulPart I=rowPowerfulPart J) (hT:rowMaskPart I Q=rowMaskPart J Q) :
    pool I Q Q0=pool J Q Q0 := by
  unfold pool
  rw [completedReflectionPool_eq_on_fiber I J Q hI hJ hQ hA hT]

end

end CompletedGauss.FreeReflection

end OAI
