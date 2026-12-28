module

public import OAI.NumberTheory.DirichletL.Dictionary.InverseRawConjugateGates
public import OAI.NumberTheory.DirichletL.Inversion.InitialExcludedForcing

@[expose] public noncomputable section

namespace OAI

open scoped Classical

namespace SevenEighths.DetectorDictionaryInverseRawInput

open CompletedGauss ActualEisensteinCubic CanonicalQuadraticSieve ConcretePrimeRowBridge FirstCauchyArithmetic SecondPassArithmetic InverseInitialArithmetic InverseInitialRayAttachment InverseInitialConjugateEnergy InverseInitialPoissonBridge InverseInitialExcludedForcing UniqueFactorizationMonoid

local notation "O"=>HeckeFamily.O

private theorem admissible_one : Admissible (1:Ideal O):=by
  refine ⟨one_ne_zero,squarefree_one,?_⟩
  simp only [normalizedFactors_one,Multiset.notMem_zero,false_implies,forall_const]

theorem input_generator_one (F:Finset (Ideal O))(hF:∀I∈F,Admissible I)
    (η:O→*ℂ)(H:Finset (primePool F)→ℂ)(u:O):
    letI:∀i:primePool F,(Ideal.span {poolPrimary F i}).IsMaximal:=
      fun i=>by rw [poolPrimary_span F hF i];infer_instance;
    inputConjugateRow (poolPrimary F) (poolPrimary_good F hF) Finset.univ η
      (primaryGenerator (1:Ideal O)) 1 1 H u=
    inputConjugateRow (poolPrimary F) (poolPrimary_good F hF) Finset.univ η 1 1 1 H u:=by
  let:∀i:primePool F,(Ideal.span {poolPrimary F i}).IsMaximal:=
    fun i=>by rw [poolPrimary_span F hF i];infer_instance
  rw [initial_input_row (poolPrimary F) (poolPrimary_good F hF),
    initial_input_row (poolPrimary F) (poolPrimary_good F hF)]
  unfold supportConjugateSum
  apply Finset.sum_congr rfl
  intro A hA
  have hm:rowCoprimeMask (fun i=>Ideal.span {poolPrimary F i}) A
      (primaryGenerator 1)=1:=by
    rw [funext (poolPrimary_span F hF)]
    exact selected_mask F 1 admissible_one A isCoprime_one_right
  have ho:rowCoprimeMask (fun i=>Ideal.span {poolPrimary F i}) A 1=1:=by
    simp [rowCoprimeMask,Ideal.IsPrime.one_notMem]
  grind

theorem complete_pool_selector (E:Finset (Ideal O))(hE:∀P∈E,Prime P)
    (Dpool:ℕ)(hbad:fixedBadPrimes⊆E)(W:ℝ→ℂ)(b Z r:ℝ)
    (hZ:0<Z)(hW:∀x,W x≠0→x≤b)(hbudget:b*Z^r≤(Dpool:ℝ)):
    let F:=InitialMeanSquare.outsideSquarefreeIdeals E Dpool;
    ∀A:Finset (primePool F),
      (if ∏i∈A,i.val ∈F then W (((∏i∈A,i.val).absNorm:ℝ)/Z^r) else 0)=
        W (((∏i∈A,i.val).absNorm:ℝ)/Z^r):=by
  intro F A
  by_cases hw:W ((∏i∈A,i.val).absNorm /Z^r)=0
  · grind
  have hprod:=InitialMeanSquare.poolProduct_admissible F (InitialMeanSquare.outsideSquarefree_admissible E Dpool hbad) A
  exact ite_eq_left (by
      apply Finset.mem_filter.mpr
      refine ⟨mem_outsideIdealsUpTo.mpr ⟨Nat.one_le_iff_ne_zero.mpr (Ideal.absNorm_eq_zero_iff.not.mpr hprod.1),?_,pool_product_outside F E hE
            (fun I hI=>(mem_outsideIdealsUpTo.mp (Finset.mem_filter.mp hI).1).2.2) A⟩,hprod.2.1⟩
      · exact_mod_cast ((div_le_iff₀ (Real.rpow_pos_of_pos hZ r)).mp (hW _ hw)).trans hbudget)

theorem original_complete_star_input
    (E:Finset (Ideal O))(hE:∀P∈E,Prime P)(Dpool:ℕ)(hbad:fixedBadPrimes⊆E)
    (η:Ideal O→*ℂ)(W:ℝ→ℂ)(b Z r:ℝ)(hZ:0<Z)
    (hW:∀x,W x≠0→x≤b)(hbudget:b*Z^r≤(Dpool:ℝ))(u:O):
    let F:=InitialMeanSquare.outsideSquarefreeIdeals E Dpool;
    let hF:=InitialMeanSquare.outsideSquarefree_admissible E Dpool hbad;
    letI:∀i:primePool F,(Ideal.span {poolPrimary F i}).IsMaximal:=
      fun i=>by rw [poolPrimary_span F hF i];infer_instance;
    star (originalTotalPolynomial F 1 η (fun _=>1) W Z r 0 u)=
      ((Z^(-r/2):ℝ):ℂ)*inputConjugateRow (poolPrimary F) (poolPrimary_good F hF)
        Finset.univ (elementCharacter (conjugateIdealCharacter η)) 1 1 1
        (initialTest (poolPrimary F) (fun _=>1) (fun x=>star (W x)) Z r) u:=by
  intro F hF
  let:∀i:primePool F,(Ideal.span {poolPrimary F i}).IsMaximal:=
    fun i=>by rw [poolPrimary_span F hF i];infer_instance
  have he:=selected_conjugate_row F hF 1 admissible_one (fun _ _=>isCoprime_one_right)
    (conjugateIdealCharacter η) (fun I=>star (W ((I.absNorm:ℝ)/Z^r))) u
  dsimp only at he
  rw [input_generator_one F hF, show (fun A:Finset (primePool F)=> if ∏i∈A,i.val ∈F then star (W (((∏i∈A,i.val).absNorm:ℝ)/Z^r)) else 0)= initialTest (poolPrimary F) (fun _=>1) (fun x=>star (W x)) Z r by
      funext A
      rw [complete_pool_selector E hE Dpool hbad (fun x=>star (W x)) b Z r hZ
        (fun x hx=>hW x (by grind)) hbudget]
      simp only [initialTest,one_mul,InitialMeanSquare.poolPrimary_norm F hF]
      rfl] at he
  rw [←he]
  unfold originalTotalPolynomial
  simp only [add_zero,map_one,mul_one,star_mul,star_sum,show star ((Z^(-r/2):ℝ):ℂ)=((Z^(-r/2):ℝ):ℂ) by simp,
    conjugateIdealCharacter_apply,heckeIdealCharacter_apply]
  rw [mul_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro I hI
  simp only [star_intCast]
  ring

theorem original_complete_child_norm
    (E:Finset (Ideal O))(hE:∀P∈E,Prime P)(Dpool:ℕ)(hbad:fixedBadPrimes⊆E)
    (η:Ideal O→*ℂ)(W:ℝ→ℂ)(b Z r t:ℝ)(hZ:0<Z)
    (hW:∀x,W x≠0→x≤b)(hbudget:b*Z^r≤(Dpool:ℝ))(u:O):
    let F:=InitialMeanSquare.outsideSquarefreeIdeals E Dpool;
    let hF:=InitialMeanSquare.outsideSquarefree_admissible E Dpool hbad;
    letI:∀i:primePool F,(Ideal.span {poolPrimary F i}).IsMaximal:=
      fun i=>by rw [poolPrimary_span F hF i];infer_instance;
    ‖originalTotalPolynomial F 1 η (fun _=>1) (InverseMoment.childLogTest W t) Z r 0 u‖^2=
      ‖((Z^(-r/2):ℝ):ℂ)*inputConjugateRow (poolPrimary F) (poolPrimary_good F hF)
        Finset.univ (elementCharacter (conjugateIdealCharacter η)) 1 1 1
        (initialTest (poolPrimary F) (fun _=>1)
          (InverseMoment.childLogTest (fun x=>star (W x)) (-t)) Z r) u‖^2:=by
  intro F hF
  let:∀i:primePool F,(Ideal.span {poolPrimary F i}).IsMaximal:=
    fun i=>by rw [poolPrimary_span F hF i];infer_instance
  have he:=original_complete_star_input E hE Dpool hbad η
    (InverseMoment.childLogTest W t) b Z r hZ (by
        intro x hx
        exact hW x ((mul_ne_zero_iff.mp hx).1)) hbudget u
  rw [DetectorDictionaryInverseRawConjugateGates.childLogTest_conjugate] at he
  simpa  using congrArg (fun z=>‖z‖^2) he
