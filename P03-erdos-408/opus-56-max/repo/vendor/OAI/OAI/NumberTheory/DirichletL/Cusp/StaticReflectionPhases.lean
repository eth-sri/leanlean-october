module

public import OAI.NumberTheory.DirichletL.RowCompletion.FixedCuspBranches

@[expose] public noncomputable section

namespace OAI

open MulChar Filter Finset Complex ActualEisensteinCubic ShortDraftLatticeCount ConcreteTraceCRT Ideal NumberField UniqueFactorizationMonoid Set

open scoped Classical

section

open scoped MatrixGroups

namespace ShortDraftCusp

open CubicEisenstein

lemma A4PhaseFromResidue_norm (c0) (hc0:c0≠0)
    (v) (x) :
    ‖A4PhaseFromResidue c0 hc0 v x‖=1 := by
  let:Finite (Eis⧸Ideal.span {ramifiedTraceLambda^3*c0}):=
    finite_quotient_span (A4_bad_modulus_ne_zero c0 hc0)
  unfold A4PhaseFromResidue
  simp

end ShortDraftCusp

namespace CubicEisenstein

open CompletedGauss ShortDraftCusp

lemma sourceFrequencyAngle_norm_le_one (h:Eis) : ‖sourceFrequencyAngle h‖≤1 := by
  by_cases hh:h=0
  · simp only [hh,sourceFrequencyAngle,map_zero,norm_zero,Complex.ofReal_zero,div_zero]
    norm_num
  · exact (sourceFrequencyAngle_norm h hh).le

namespace FixedCuspShape

variable {H:SL(2,Eis)} (s:FixedCuspShape H)

variable (c0 : Eis) (hc0 : c0≠0) (v : Eis⧸Ideal.span {ramifiedTraceLambda^3*c0}) (dualNumerator : ℕ→Ideal Eis→Ideal Eis→Eis) (u : Eisˣ) (m : ℕ) (I J : Ideal Eis)

def reflectionStaticPhase  :=
  sourceFrequencyAngle (fixedCuspArrayIndex u m I J)*
    ShortDraftTrace.breveE (-cuspFrequency (fixedCuspArrayIndex u m I J)*
      eisEmbedding (s.upper 0 0*s.upper 0 1)/ sourceCuspScale s.index)*
    A4PhaseFromResidue c0 hc0 v (dualNumerator m I J)

lemma reflectionStaticPhase_norm_le_one : ‖s.reflectionStaticPhase c0 hc0 v dualNumerator u m I J‖≤1 := by
  simp only [reflectionStaticPhase,norm_mul,breveE_norm,A4PhaseFromResidue_norm,mul_one]
  exact sourceFrequencyAngle_norm_le_one _

lemma fixedCuspArrayWithPhase_reflectionStaticPhase :
    fixedCuspArrayWithPhase s.index u (s.reflectionStaticPhase c0 hc0 v dualNumerator u) m I J=
      s.amplitude u m I J*A4PhaseFromResidue c0 hc0 v (dualNumerator m I J) := by
  unfold fixedCuspArrayWithPhase reflectionStaticPhase amplitude
  ring

end FixedCuspShape

end CubicEisenstein

end

namespace CanonicalRowCompletion

open CanonicalQuadraticSieve CanonicalCoefficientClass

variable (q : ℕ)

def reflectionConductor : Eis := (2592*q:ℕ)

def reflectionExcludedPrimes : Finset (Ideal Eis) :=
  gcdMaskPrimes (Ideal.span {reflectionConductor q})

lemma reflectionConductor_ne_zero (hq:q≠0) : reflectionConductor q≠0 := by
  unfold reflectionConductor
  exact_mod_cast Nat.mul_ne_zero (by decide) hq

lemma reflectionConductor_ideal :
    Ideal.span {reflectionConductor q}=
      Ideal.span { 9 }*(fixedBaseConductor q*Ideal.span { 72 }) := by
  rw [fixedBaseConductor_principal,Ideal.span_singleton_mul_span_singleton,
    Ideal.span_singleton_mul_span_singleton]
  congr 1
  unfold reflectionConductor
  push_cast
  ring_nf

lemma reflectionExcludedPrimes_bad :
    fixedBadPrimes⊆reflectionExcludedPrimes q := Finset.subset_union_left

lemma reflectionExcludedPrimes_prime (P)
    (hP:P∈reflectionExcludedPrimes q) : Prime P := by
  let:P.IsMaximal:=gcdMaskPrimes_maximal _ ⟨P,hP⟩
  exact Ideal.prime_of_isPrime (NeZero.ne P) inferInstance

lemma reflectionConductor_prime_mem (hq:q≠0) (P)
    (hP:Prime P) (hd:P∣Ideal.span {reflectionConductor q}) :
    P∈reflectionExcludedPrimes q := by
  apply Finset.mem_union_right
  apply Multiset.mem_toFinset.mpr
  exact (Ideal.mem_normalizedFactors_iff (Ideal.span_singleton_eq_bot.not.mpr
    (reflectionConductor_ne_zero q hq))).mpr ⟨Ideal.isPrime_of_prime hP,Ideal.dvd_iff_le.mp hd⟩

lemma reflectionExcludedGenerator_ne_zero :
    excludedGenerator (reflectionExcludedPrimes q)≠0 := by
  apply ConcretePrimeRowBridge.idealGenerator_ne_zero
  exact Finset.prod_ne_zero_iff.mpr (fun P hP=>(reflectionExcludedPrimes_prime q P hP).ne_zero)

lemma reflectionExcludedGenerator_bad :
    lambda∣excludedGenerator (reflectionExcludedPrimes q) ∧
      2 ∣excludedGenerator (reflectionExcludedPrimes q) := by
  constructor
  · apply Ideal.mem_span_singleton.mp
    exact excludedGenerator_mem _ (reflectionExcludedPrimes_bad q (by simp [fixedBadPrimes]))
  · apply Ideal.mem_span_singleton.mp
    exact excludedGenerator_mem _ (reflectionExcludedPrimes_bad q (by simp [fixedBadPrimes]))

end CanonicalRowCompletion

namespace CompletedGauss

lemma prime_dvd_rowResidualPart_iff (I Q P:Ideal Eis) (hP:Prime P) :
    P∣rowResidualPart I Q ↔ P∈normalizedFactors (rowSimplePart I) ∧ ¬P∣Q := by
  have hm:=UniqueFactorizationMonoid.mem_normalizedFactors_iff
    (squarefreeResidualPart_ne_zero (rowSimplePart I) Q) (p:=P)
  simp only [hP,true_and] at hm
  change P∣squarefreeResidualPart (rowSimplePart I) Q ↔ _
  rw [←hm]
  simp only [normalizedFactors_squarefreeResidualPart,Multiset.mem_filter]

end CompletedGauss

open scoped MatrixGroups

namespace ShortDraftCusp

open CubicEisenstein CubicKubota CubicJacobiGlobal

variable (M : SL(2,Eis))

lemma A3_ramified_relative_primary (u)
    (hG:M*(lowerCuspMatrix u)⁻¹∈levelThree) :
    lambda^2∣ M 0 0-u*M 0 1 -1 := by
  have hA:=levelThree_primary ⟨M*(lowerCuspMatrix u)⁻¹,hG⟩
  rwa [A3_ramified_relative_matrix] at hA

variable (M0 : SL(2,Eis))

theorem A3_ramified_fixed_sector_character (N u q r)
    (hG:M*(lowerCuspMatrix u)⁻¹∈levelThree)
    (hG0:M0*(lowerCuspMatrix u)⁻¹∈levelThree)
    (ha:lambda^2∣M 0 0-1) (ha0:lambda^2∣M0 0 0-1)
    (hr:lambda^2∣r-1) (hC:M 1 0= u*q *r)
    (h9N: 9 ∣N) (hqN:q∣N) (huN:u∣N)
    (hA:N∣M 0 0-M0 0 0) (hB:N∣M 0 1-M0 0 1) :
    complexCharacter ⟨M*(lowerCuspMatrix u)⁻¹,hG⟩=
      eisEmbedding (symbol (-u) (M0 0 0-u*M0 0 1)*symbol q (M0 0 0))*
        eisEmbedding (symbol (M 0 0) r) := by
  rw [show complexCharacter ⟨M*(lowerCuspMatrix u)⁻¹,hG⟩= eisEmbedding (symbol (-u) (M 0 0-u*M 0 1)*symbol q (M 0 0))* eisEmbedding (symbol (M 0 0) r) by
      have hA:=levelThree_primary ⟨M*(lowerCuspMatrix u)⁻¹,hG⟩
      rw [A3_ramified_relative_matrix] at hA
      rw [A3_ramified_literal_character,hC,show u*q *r=u*(q*r) by ring,
        A3_ramified_global_factor _ _ _ _ _ _ (by
            have hd:=M.property
            simp only [Matrix.det_fin_two,hC] at hd
            linear_combination hd) ha hA hr,map_mul], A3_ramified_fixed_factor_congr N q u (M 0 0) (M0 0 0) (M 0 1) (M0 0 1)
    h9N hqN huN ha ha0 (A3_ramified_relative_primary M u hG)
    (A3_ramified_relative_primary M0 u hG0) hA hB]

theorem A3_unramified_fixed_sector_character (u c0 r)
    (hG:M*(A3WeylCusp u)⁻¹∈levelThree)
    (hc:lambda^2∣M 1 0-1) (h9: 9 ∣M 0 0*M 1 1) (hC:M 1 0=c0*r)
    (hA:c0∣M 0 0-M0 0 0) :
    complexCharacter ⟨M*(A3WeylCusp u)⁻¹,hG⟩=
      eisEmbedding (symbol (M0 0 0) c0)*eisEmbedding (symbol (M 0 0) r) := by
  rw [show complexCharacter ⟨M*(A3WeylCusp u)⁻¹,hG⟩= eisEmbedding (symbol (M 0 0) c0)*eisEmbedding (symbol (M 0 0) r) by
      have hb:=levelThree_primary ⟨M*(A3WeylCusp u)⁻¹,hG⟩
      rw [A3_unramified_relative_matrix] at hb
      rw [hC] at hc
      rw [A3_unramified_literal_character,A3_unramified_global_factor _ _ _ _ _ (by simpa only [Matrix.det_fin_two,hC] using M.property) hb hc h9,map_mul],
    symbol_congr hA]

end ShortDraftCusp

namespace CubicEisenstein

section

open CubicJacobiGlobal ShortDraftCusp ShortDraftCRT FiniteGaussPhase

structure ControlledStratumArithmetic {ι:Type*} [Fintype ι]
    (p:ι→Eis) (N a0 c0:Eis) (numeratorMode:Bool) where
  lift : (∀i,(Eis⧸Ideal.span {p i})ˣ)→ι→Eis
  lift_period : ∀v i,N^2∣lift v i
  lift_residue : ∀v i,Ideal.Quotient.mk (Ideal.span {p i}) (lift v i)=(v i:Eis⧸Ideal.span {p i})
  U : Eis
  w : Eis
  bezout : U* ∏i,p i + ramifiedTraceLambda^3*w *c0=1
  sigma : ∀i,(Eis⧸Ideal.span {p i})ˣ
  epsilon : ∀i,(Eis⧸Ideal.span {p i})ˣ
  sigma_value : ∀i,(sigma i:Eis⧸Ideal.span {p i})=
    Ideal.Quotient.mk (Ideal.span {p i}) (ramifiedTraceLambda^2*c0*cofactor p i)
  epsilon_value : ∀i,Ideal.Quotient.mk (Ideal.span {p i}) (ramifiedTraceLambda^3*c0*cofactor p i)*
    (sigma i:Eis⧸Ideal.span {p i})*(epsilon i:Eis⧸Ideal.span {p i})=-1
  matrix : (∀i,(Eis⧸Ideal.span {p i})ˣ)→SL(2,Eis)
  numerator : ∀v,matrix v 0 0=finiteCrossNumerator a0 c0 ramifiedTraceLambda p (lift v)
  denominator : ∀v,matrix v 1 0=c0*∏i,p i
  matrix_fixed : ∀v i j,N∣matrix v i j-matrix (fun _=>1) i j
  conditions : ∀v,if numeratorMode then
    (9:Eis)∣matrix v 0 1 ∧ (3:Eis)∣matrix v 1 1-1
    else (3:Eis)∣matrix v 0 1+1 ∧ (9:Eis)∣matrix v 1 1

theorem exists_controlledStratumArithmetic {ι:Type*} [Fintype ι]
    (p:ι→Eis) [∀i,(Ideal.span {p i}).IsMaximal] (hp:∀i,p i≠0)
    (hcop:Pairwise (Function.onFun IsCoprime (fun i=>Ideal.span {p i})))
    (hprimary:∀i,lambda^2∣p i-1)
    (N a0 c0:Eis) (hc0:c0≠0) (hN:(9:Eis)*c0∣N)
    (mode:Bool) (hbase:if mode then lambda^2∣a0-1 else lambda^2∣c0-1)
    (hac:IsCoprime a0 c0) (hNp:∀i,IsCoprime N (p i)) :
    Nonempty (ControlledStratumArithmetic p N a0 c0 mode) := by
  have h9N := (dvd_mul_right 9 c0).trans hN
  have hcN := (dvd_mul_left c0 9).trans hN
  let r:Eis:=∏i,p i
  have hr := primary_finset_product Finset.univ p (fun i _=>hprimary i)
  have hNr:IsCoprime N r:=IsCoprime.prod_right (fun i _=>hNp i)
  have hrNc := hNr.symm.mul_right
    (hNr.symm.of_isCoprime_of_dvd_right hcN)
  obtain ⟨U,w,huw⟩:=hNr.symm.of_isCoprime_of_dvd_right ((show ramifiedTraceLambda^3*c0∣9*c0 by
          refine ⟨ramifiedTraceLambda,?_⟩
          rw [←A4_traceLambda_pow_four]
          ring).trans hN)
  have hbez:U*r+ ramifiedTraceLambda^3*w *c0=1 := by linear_combination huw
  obtain ⟨σ,ε,hσ,hε⟩:=exists_A4_local_units p hp hcop c0 U w hbez
  have hlf (v:∀i,(Eis⧸Ideal.span {p i})ˣ):=show ∃h:ι→Eis,(∀i,N^2∣h i) ∧ (∀i,Ideal.Quotient.mk (Ideal.span {p i}) (h i)=(v i:Eis⧸Ideal.span {p i})) ∧ ∀i,IsCoprime (h i) (p i) by
      have hx (i:ι) := exists_frequency_lift (N^2) (p i)
        (Quotient.out (v i:Eis⧸Ideal.span {p i})) (hNp i).pow_left
      choose h hh hd using hx
      have he (i:ι):Ideal.Quotient.mk (Ideal.span {p i}) (h i)= v i := by
        calc
          _=_ :=
            Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr (hd i))
          _=_:=Ideal.Quotient.mk_out _
      refine ⟨h,hh,he,?_⟩
      intro i
      apply IsCoprime.symm
      apply (isUnit_quotient_span_iff (p i) (h i)).mp
      rw [he]
      simp
  choose lift hlift hres hlcop using hlf
  let a:=fun v=>finiteCrossNumerator a0 c0 ramifiedTraceLambda p (lift v)
  have hap (ha0:lambda^2∣a0-1):∀v,lambda^2∣a v-1 := by
    intro v
    convert dvd_add ((lambda_sq_dvd_three.trans
          ((show (3:Eis)∣9 from ⟨3,by norm_num⟩).trans h9N)).trans (finiteCrossNumerator_fixed N a0 c0 ramifiedTraceLambda p (lift v)
          (fun i=>(dvd_pow_self N (by decide)).trans (hlift v i)))) (primary_mul a0 r ha0 hr) using 1 ; ring
  have hacop:∀v,IsCoprime (a v) (c0*r) := by
    intro v
    exact show IsCoprime (finiteCrossNumerator a0 c0 ramifiedTraceLambda p (lift v)) (c0*∏i,p i) by
        have hpair : Pairwise (Function.onFun IsCoprime p) := (by
              intro i k hik
              exact (Ideal.isCoprime_span_singleton_iff _ _).mp (hcop hik))
        have hc := (fun i=>(hNp i).of_isCoprime_of_dvd_left hcN)
        have hl : ∀i,IsCoprime ramifiedTraceLambda (p i) := (fun i=>(hNp i).of_isCoprime_of_dvd_left ((show ramifiedTraceLambda∣9 by
                  rw [←A4_traceLambda_pow_four]
                  simp).trans h9N))
        have hh := (hlcop v)
        apply ((CanonicalRowCompletion.isCoprime_congr_mod c0 _ _ (by
                refine ⟨ramifiedTraceLambda^2* ∑i,(lift v) i*cofactor p i,?_⟩
                unfold finiteCrossNumerator
                ring)).mpr (hac.symm.mul_right (IsCoprime.prod_right (fun i _=>hc i)))).symm.mul_right
        apply IsCoprime.prod_right
        intro i hi
        have he:=finiteCrossNumerator_local a0 c0 ramifiedTraceLambda p (lift v) i
        rw [←map_mul] at he
        exact ((CanonicalRowCompletion.isCoprime_congr_mod (p i) _ _ (Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp he))).mpr ((((hl i).symm.pow_right).mul_right (hc i).symm).mul_right (IsCoprime.prod_right (fun k hk=>hpair (Ne.symm (Finset.mem_erase.mp hk).1))) |>.mul_right (hh i).symm)).symm
  have hfixed:∀v z,(fun _=>()) v=()→N*c0∣a v-a z := by
    intro v z _
    exact finiteCrossNumerator_fixed_sector N a0 c0 ramifiedTraceLambda p (lift v)
      p (lift z) hcN (hlift v) (hlift z) (by simp)
  obtain ⟨b,d,C,hdet,hconditions,hmat⟩:=show ∃(b d:(∀i,(Eis⧸Ideal.span {p i})ˣ)→Eis) (C:Matrix (Fin 2) (Fin 2) (Eis⧸Ideal.span {N})), (∀v,a v*d v-b v*(c0*r)=1) ∧ (∀v,if mode then 9∣b v ∧ 3∣d v-1 else 3∣b v+1 ∧ 9∣d v) ∧ ∀v,(!![a v,b v;c0*r,d v]).map (Ideal.Quotient.mk (Ideal.span {N}))=C by
      cases mode
      · obtain ⟨b,d,C,hd,hb,hz,hm⟩:=exists_primary_denominator_sector_completions N c0 h9N hbase
          (fun _=>()) a (fun _=>r)
          (fun _=>hr) hacop (fun _=>hrNc) (fun v z _=>hfixed v z rfl) (fun _ _ _=>by simp)
        exact ⟨b,d,C _,hd,fun v=>⟨hb v,hz v⟩,hm⟩
      · obtain ⟨b,d,C,hd,hb,hz,hm⟩:=exists_primary_numerator_sector_completions N c0 hc0 h9N
          (fun _=>()) a (fun _=>r)
          (hap hbase) (fun _=>hr) hacop (fun _=>hrNc)
          (fun v z _=>hfixed v z rfl) (fun _ _ _=>by simp)
        exact ⟨b,d,C _,hd,fun v=>⟨hb v,hz v⟩,hm⟩
  let mat:=fun v=>controlledCompletionMatrix (a v) (b v) (c0*r) (d v) (hdet v)
  have hentry (v:∀i,(Eis⧸Ideal.span {p i})ˣ) (i j:Fin 2):
      N∣(mat v) i j-(mat (fun _=>1)) i j := by
    have he:=congrArg (fun T=>T i j)
      ((hmat v).trans (hmat (fun _=>1)).symm)
    change Ideal.Quotient.mk (Ideal.span {N}) ((mat v) i j)=
      Ideal.Quotient.mk (Ideal.span {N}) ((mat _) i j) at he
    exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp he)
  exact ⟨{
    lift := lift
    lift_period := hlift
    lift_residue := hres
    U := U
    w := w
    bezout := hbez
    sigma := σ
    epsilon := ε
    sigma_value := hσ
    epsilon_value := hε
    matrix := mat
    numerator := fun _=>rfl
    denominator := fun _=>rfl
    matrix_fixed := hentry
    conditions := hconditions
  }⟩

end

open CubicKubota CubicJacobiGlobal ShortDraftCusp ShortDraftCRT

namespace ControlledStratumArithmetic

variable {ι:Type*} [Fintype ι] {p:ι→Eis} {N a0 c0:Eis} {mode:Bool}

section
variable (D : ControlledStratumArithmetic p N a0 c0 mode)

section
variable (v : ∀i,(Eis⧸Ideal.span {p i})ˣ)

lemma frequency_congruence (i) :
    Ideal.Quotient.mk (Ideal.span {p i}) (D.matrix v 0 0)=
      D.sigma i * v i := by
  rw [D.numerator,finiteCrossNumerator_local,D.sigma_value,D.lift_residue]

lemma numerator_congruence :
    N∣D.matrix v 0 0-a0*∏i,p i := by
  rw [D.numerator]
  exact finiteCrossNumerator_fixed N a0 c0 ramifiedTraceLambda p (D.lift v)
    (fun i=>(dvd_pow_self N (by decide)).trans (D.lift_period v i))

end

section
variable (h3N : (3:Eis)∣N) (hr : lambda^2∣(∏i,p i)-1)
include h3N hr

lemma numerator_mod_three
    (v:∀i,(Eis⧸Ideal.span {p i})ˣ) : 3 ∣D.matrix v 0 0-a0 := by
  convert dvd_add (h3N.trans (D.numerator_congruence v))
    (dvd_mul_of_dvd_right (three_dvd_primary_sub_one (∏i,p i) hr) a0) using 1 ; ring

lemma numerator_primary (ha:lambda^2∣a0-1)
    (v:∀i,(Eis⧸Ideal.span {p i})ˣ) : lambda^2∣D.matrix v 0 0-1 := by
  convert dvd_add (lambda_sq_dvd_three.trans (D.numerator_mod_three h3N hr v)) ha using 1 ; ring

end

lemma denominator_primary
    (hr:lambda^2∣ ∏i,p i -1) (hc:lambda^2∣c0-1)
    (v:∀i,(Eis⧸Ideal.span {p i})ˣ) : lambda^2∣D.matrix v 1 0-1 := by
  rw [D.denominator]
  exact primary_mul c0 (∏i,p i) hc hr

end

lemma ramified_relative (D:ControlledStratumArithmetic p N a0 c0 true)
    (h3N: 3 ∣N) (hr:lambda^2∣ ∏i,p i -1) (ha:lambda^2∣a0-1)
    (u) (hcu: 3 ∣c0-u) (v:∀i,(Eis⧸Ideal.span {p i})ˣ) :
    D.matrix v*(lowerCuspMatrix u)⁻¹∈levelThree := by
  have hcond := D.conditions v
  apply A3_ramified_mem_levelThree
  · exact three_dvd_primary_sub_one _ (D.numerator_primary h3N hr ha v)
  · exact (show (3:Eis)∣9 from ⟨3,by norm_num⟩).trans hcond.1
  · rw [D.denominator]
    convert dvd_add (dvd_mul_of_dvd_right (three_dvd_primary_sub_one (∏i,p i) hr) c0) hcu using 1 ; ring
  · exact hcond.2

lemma unramified_relative (D:ControlledStratumArithmetic p N a0 c0 false)
    (h3N: 3 ∣N) (hr:lambda^2∣ ∏i,p i -1) (hc:lambda^2∣c0-1)
    (u) (hau: 3 ∣a0-u) (v:∀i,(Eis⧸Ideal.span {p i})ˣ) :
    D.matrix v*(A3WeylCusp u)⁻¹∈levelThree := by
  have hcond := D.conditions v
  apply A3_unramified_mem_levelThree
  · convert dvd_add (D.numerator_mod_three h3N hr v) hau using 1 ; ring
  · exact hcond.1
  · exact three_dvd_primary_sub_one _ (D.denominator_primary hr hc v)
  · exact (show (3:Eis)∣9 from ⟨3,by norm_num⟩).trans hcond.2

section
variable (D : ControlledStratumArithmetic p N a0 c0 mode)

lemma inverse_fixed
    (hN: 9 *c0∣N) (v:∀i,(Eis⧸Ideal.span {p i})ˣ) :
    ramifiedTraceLambda^3*c0∣D.matrix v 1 1-D.matrix (fun _=>1) 1 1 := ((show ramifiedTraceLambda^3*c0∣9*c0 by
      refine ⟨ramifiedTraceLambda,?_⟩
      rw [←A4_traceLambda_pow_four]
      ring).trans hN).trans (D.matrix_fixed v 1 1)

lemma determinant
    (v:∀i,(Eis⧸Ideal.span {p i})ˣ) :
    D.matrix v 0 0*D.matrix v 1 1-D.matrix v 0 1*(c0*∏i,p i)=1 := by
  simpa only [Matrix.det_fin_two,D.denominator] using (D.matrix v).property

end

def ramifiedFixedFactor (D:ControlledStratumArithmetic p N a0 c0 true) (u q:Eis)  :=
  eisEmbedding (symbol (-u) (D.matrix (fun _=>1) 0 0-u*D.matrix (fun _=>1) 0 1)*
    symbol q (D.matrix (fun _=>1) 0 0))

def unramifiedFixedFactor (D:ControlledStratumArithmetic p N a0 c0 false)  :=
  eisEmbedding (symbol (D.matrix (fun _=>1) 0 0) c0)

theorem ramified_character (D:ControlledStratumArithmetic p N a0 c0 true)
    (hN:(9:Eis)*c0∣N) (hr:lambda^2∣(∏i,p i)-1) (ha:lambda^2∣a0-1)
    (u q:Eis) (hc0:c0=u*q) (hcu:(3:Eis)∣c0-u)
    (v:∀i,(Eis⧸Ideal.span {p i})ˣ) :
    complexCharacter ⟨D.matrix v*(lowerCuspMatrix u)⁻¹,
      D.ramified_relative ((show (3:Eis)∣9 from ⟨3,by norm_num⟩).trans
        ((dvd_mul_right 9 c0).trans hN)) hr ha u hcu v⟩=
      D.ramifiedFixedFactor u q*eisEmbedding (symbol (D.matrix v 0 0) (∏i,p i)) := by
  have h9N := (dvd_mul_right 9 c0).trans hN
  have h3N := (show (3:Eis)∣9 from ⟨3,by norm_num⟩).trans h9N
  have hcN := (dvd_mul_left c0 9).trans hN
  exact A3_ramified_fixed_sector_character _ _ N u q _
    _ (D.ramified_relative h3N hr ha u hcu (fun _=>1))
    (D.numerator_primary h3N hr ha v) (D.numerator_primary h3N hr ha (fun _=>1)) hr
    (by rw [D.denominator,hc0]) h9N
    ((hc0 ▸ dvd_mul_left q u).trans hcN) ((hc0 ▸ dvd_mul_right u q).trans hcN)
    (D.matrix_fixed v 0 0) (D.matrix_fixed v 0 1)

theorem unramified_character (D:ControlledStratumArithmetic p N a0 c0 false)
    (hN:(9:Eis)*c0∣N) (hr:lambda^2∣(∏i,p i)-1) (hc:lambda^2∣c0-1)
    (u:Eis) (hau:(3:Eis)∣a0-u) (v:∀i,(Eis⧸Ideal.span {p i})ˣ) :
    complexCharacter ⟨D.matrix v*(A3WeylCusp u)⁻¹,
      D.unramified_relative ((show (3:Eis)∣9 from ⟨3,by norm_num⟩).trans
        ((dvd_mul_right 9 c0).trans hN)) hr hc u hau v⟩=
      D.unramifiedFixedFactor*eisEmbedding (symbol (D.matrix v 0 0) (∏i,p i)) := by
  have hcond:=D.conditions v
  exact A3_unramified_fixed_sector_character _ _ u c0 _
    _ (D.denominator_primary hr hc v)
    (dvd_mul_of_dvd_right hcond.2 _) (D.denominator v)
    (((dvd_mul_left c0 9).trans hN).trans (D.matrix_fixed v 0 0))

