module

public import OAI.NumberTheory.DirichletL.Inversion.InitialCompletePool

@[expose] public noncomputable section

namespace OAI.SevenEighths.InverseInitialExcludedPool
open scoped Classical
open ActualEisensteinCubic CanonicalQuadraticSieve ConcretePrimeRowBridge InverseInitialOverlap
open InverseInitialCommonTuples InverseInitialCompletePool InverseInitialPoissonBridge

def outside (E:EisIdeals)(I:EisIdeal):Prop:=∀P∈E,¬P∣I

section
variable (A E:EisIdeals)

def originalOutside :EisIdeals:=A.filter <| outside E

theorem column_outside {P j c:EisIdeal}
    (hE:∀Q∈E,Prime Q)(hj:j∣P)(hP:outside E P)
    (hA:∀n∈A,outside E n)(hc:c∈columns A P j):outside E c := by
  obtain ⟨n,hn,rfl⟩:=Finset.mem_image.mp hc
  obtain ⟨hnA,hns,hg⟩:=mem_original.mp hn
  have hjn :=hg ▸ GCDMonoid.gcd_dvd_left n P
  intro Q hQ hd
  rcases hE Q hQ |>.dvd_mul.mp hd with hn|hpr
  · exact hA n hnA Q hQ <| hn.trans <| idealQuotient_dvd hjn
  · exact hP Q hQ <| hpr.trans <| idealQuotient_dvd hj

end

theorem admissible_mem_excluded_complete (E:EisIdeals){I:EisIdeal}
    (hI:Admissible I)(hout:outside E I)(D:ℕ)(hD:I.absNorm≤D):
    I∈InitialMeanSquare.outsideSquarefreeIdeals E D := by
  apply Finset.mem_filter.mpr
  refine ⟨mem_outsideIdealsUpTo.mpr ⟨?_,hD,hout⟩,hI.2.1⟩
  exact Nat.one_le_iff_ne_zero.mpr <| Ideal.absNorm_eq_zero_iff.not.mpr hI.1

theorem exists_excluded_complete_pool {κ:Type*}(A E:EisIdeals)(T:Finset κ)
    (P:κ→EisIdeal)(j:EisIdeal)(hE:∀Q∈E,Prime Q)
    (hP:∀k∈T,Admissible (P k))(hj:∀k∈T,j∣P k)
    (hPE:∀k∈T,outside E (P k))
    (hA:∀n∈A,Squarefree n→Supported n)(bmax Xmax:ℝ)(hb:0≤bmax)(_hX:0≤Xmax):
    ∃D:ℕ,tupleColumns (originalOutside A E) T P j⊆
      InitialMeanSquare.outsideSquarefreeIdeals E D ∧
      ∀b X:ℝ,0≤b→b≤bmax→0≤X→X≤Xmax→b*X≤(D:ℝ) := by
  let D:=max (A.sup Ideal.absNorm*T.sup (fun k=>P k |>.absNorm)) ⌈bmax*Xmax⌉₊
  refine ⟨D,?_,?_⟩
  · intro c hc
    obtain ⟨k,hk,hc⟩:=Finset.mem_biUnion.mp hc
    have hcA:c∈columns A (P k) j:=by
      obtain ⟨n,hn,he⟩:=Finset.mem_image.mp hc
      refine Finset.mem_image.mpr ⟨n,?_,he⟩
      obtain ⟨hnA,hns,hg⟩:=mem_original.mp hn
      exact mem_original.mpr ⟨Finset.mem_filter.mp hnA |>.1,hns,hg⟩
    apply admissible_mem_excluded_complete E
      (columns_admissible A (hP k hk) (hj k hk) hA hcA)
      <| column_outside _ E hE (hj k hk) (hPE k hk)
        (fun n hn=>Finset.mem_filter.mp hn |>.2) hc
    exact original_column_norm_bound A (hP k hk) (hj k hk) hcA |>.trans
      <| Nat.mul_le_mul_left (A.sup Ideal.absNorm)
        (Finset.le_sup (f:=fun k=>P k |>.absNorm) hk) |>.trans <| le_max_left _ _
  · intro b X hb0 hbb hX0 hXX
    apply mul_le_mul hbb hXX hX0 hb |>.trans
    exact Nat.le_ceil (bmax*Xmax) |>.trans <| by exact_mod_cast (le_max_right
      (A.sup Ideal.absNorm*T.sup (fun k=>P k |>.absNorm)) ⌈bmax*Xmax⌉₊)

end OAI.SevenEighths.InverseInitialExcludedPool

namespace OAI.SevenEighths.InverseInitialExcludedOverlap
open scoped Classical
open ActualEisensteinCubic CanonicalQuadraticSieve InverseInitialOverlap
open InverseInitialPoissonBridge InverseInitialExcludedPool HeckeFamily

theorem reconstruct_outside (E:EisIdeals){P j c:EisIdeal}
    (hE:∀Q∈E,Prime Q)(hj:j∣P)(hP:outside E P)(hc:outside E c)
    (hres:residual P j∣c):outside E <| reconstruct P j c := by
  intro Q hQ hQn
  rcases hE Q hQ |>.dvd_mul.mp hQn with hQj|hQc
  · exact hP Q hQ <| hQj.trans hj
  · exact hc Q hQ <| hQc.trans <| idealQuotient_dvd hres

theorem columns_filter (A E:EisIdeals){P j:EisIdeal}
    (hE:∀Q∈E,Prime Q)(hPs:Squarefree P)(hj:j∣P)(hP:outside E P):
    columns (originalOutside A E) P j=(columns A P j).filter (outside E) := by
  ext c
  constructor
  · intro hc
    have hd:=mem_columns hPs hj |>.mp hc
    apply Finset.mem_filter.mpr
    refine ⟨mem_columns hPs hj |>.mpr ⟨hd.1,hd.2.1,hd.2.2.1,?_⟩,?_⟩
    · exact Finset.mem_filter.mp hd.2.2.2 |>.1
    · exact column_outside _ E hE hj hP (fun n hn=>Finset.mem_filter.mp hn |>.2) hc
  · intro hc
    obtain ⟨hcA,hout⟩:=Finset.mem_filter.mp hc
    obtain ⟨hcs,hcj,hres,hnA⟩:=mem_columns hPs hj |>.mp hcA
    exact mem_columns hPs hj |>.mpr ⟨hcs,hcj,hres,
      Finset.mem_filter.mpr ⟨hnA,reconstruct_outside E hE hj hP hout hres⟩⟩

theorem deleted_zero_outside (χ:Character)(E:EisIdeals)
    (hE:∀Q∈E,Prime Q)(I:EisIdeal)(hn:¬outside E I):
    idealCoeff (χ.excludePrimes E hE) I=0 := by
  rw [idealCoeff_excludePrimes]
  apply ite_eq_right
  intro hc
  apply hn
  intro Q hQ hd
  exact hE Q hQ |>.not_isUnit <| hc Q hQ |>.isRelPrime hd <| dvd_refl Q

theorem residual_filtered (A E:EisIdeals){P j:EisIdeal}
    (hE:∀Q∈E,Prime Q)(hPs:Squarefree P)(hj:j∣P)(hP:outside E P)
    (η:EisIdeal→*ℂ)(hη:∀I,¬outside E I→η I=0)
    (a:EisIdeal→ℂ)(W:ℝ→ℂ)(Z r z G:ℝ)(u:Eis):
    residualNormalizedPolynomial A P j η a W Z r z G u=
    residualNormalizedPolynomial (originalOutside A E) P j η a W Z r z G u := by
  unfold residualNormalizedPolynomial
  rw [columns_filter A E hE hPs hj hP,Finset.sum_filter]
  congr 1
  apply Finset.sum_congr rfl
  intro c hc
  by_cases hout:outside E c
  · rw [ite_eq_left hout]
  · rw [ite_eq_right hout]
    simp only [overlapResidualCoefficient,hη c hout,mul_zero,zero_mul]

end OAI.SevenEighths.InverseInitialExcludedOverlap

namespace OAI.SevenEighths.InverseInitialExcludedForcing
open scoped Classical
open ActualEisensteinCubic CompletedGauss CanonicalQuadraticSieve ConcretePrimeRowBridge
open FirstCauchyArithmetic SecondPassArithmetic UniqueFactorizationMonoid InverseInitialOverlap
open InverseInitialPoissonBridge InverseInitialKernelBridge InverseInitialRayAttachment
open InverseInitialArithmetic InverseInitialEnergyCallerWindow InverseInitialCommonForcing
open InverseInitialLargePool InverseInitialExcludedPool InverseInitialExcludedOverlap
open InverseInitialCommonTuples

theorem pool_product_outside (F E:EisIdeals)(hE:∀Q∈E,Prime Q)
    (hF:∀I∈F,outside E I)(A:Finset <| primePool F):
    outside E <| ∏i∈A,i.val := by
  intro Q hQ hd
  obtain ⟨i,hi,hQi⟩:=hE Q hQ |>.dvd_finsetProd_iff (fun i:primePool F=>i.val) |>.mp hd
  obtain ⟨I,hIF,hfactor⟩:=mem_primePool_iff.mp i.property
  exact hF I hIF Q hQ <| hQi.trans <| dvd_of_mem_normalizedFactors hfactor

theorem residual_excluded_forcing
    (W:ℝ→ℂ)(Z r z G b:ℝ)(hZ:0<Z)(hW:∀x,W x≠0→x≤b)
    (E:EisIdeals)(hE:∀Q∈E,Prime Q)
    {P j:EisIdeal}(hP:Admissible P)(hj:j∣P)(hPE:outside E P)
    (F:EisIdeals)(hF:∀I∈F,Admissible I)(hFE:∀I∈F,outside E I)
    (hsub:columns (originalOutside (originalSource Z r b) E) P j⊆F)
    (η:EisIdeal→*ℂ)(hη:∀I,¬outside E I→η I=0)(u:Eis):
    letI : ∀i:primePool F,⟮poolPrimary F i⟯.IsMaximal :=
      fun i=>by rw [poolPrimary_span F hF i];infer_instance
    residualNormalizedPolynomial (originalSource Z r b) P j η (fun _=>1) W Z r z G u=
      ((Z^(-(r+z-2*G)/2):ℝ):ℂ)*inputConjugateRow
        (poolPrimary F) (poolPrimary_good F hF) Finset.univ
        (elementCharacter η) (primaryGenerator j) 1 1
        (fun A=>if residual P j∣(∏i∈A,i.val) then
          residualOverlapWindow P j W Z z G
            <| 𝒩 (∏i∈A,i.val)/Z^(r+z-2*G) else 0) u := by
  let : ∀i:primePool F,⟮poolPrimary F i⟯.IsMaximal :=
    fun i=>by rw [poolPrimary_span F hF i];infer_instance
  rw [residual_filtered _ E hE hP.2.1 hj hPE η hη,
    residual_eq_large_input _ F hP hj hF hsub η (fun _=>1) W Z r z G u]
  simp only [one_mul]
  apply congrArg fun v =>((Z^(-(r+z-2*G)/2):ℝ):ℂ)*v
  rw [initial_input_row (poolPrimary F) <| poolPrimary_good F hF,
    initial_input_row (poolPrimary F) <| poolPrimary_good F hF]
  unfold supportConjugateSum
  apply Finset.sum_congr rfl
  intro A hA
  have he:=common_selector_window W Z r z G b hZ hW hP hj F hF A
  have hm:rowCoprimeMask (⟮poolPrimary F ·⟯) A
      (primaryGenerator j)=rowCoprimeMask (fun i:primePool F=>i.val) A (primaryGenerator j):=by
    congr 1
    funext i
    exact poolPrimary_span F hF i
  have hmem:(∏i∈A,i.val)∈columns (originalOutside (originalSource Z r b) E) P j↔
      (∏i∈A,i.val)∈columns (originalSource Z r b) P j:=by
    rw [columns_filter _ E hE hP.2.1 hj hPE,Finset.mem_filter]
    exact and_iff_left <| pool_product_outside F E hE hFE A
  grind

variable {κ:Type*}

theorem original_tuples_excluded_input
    (W:ℝ→ℂ)(Z r z G b:ℝ)(hZ:0<Z)(hW:∀x,W x≠0→x≤b)
    (E:EisIdeals)(hE:∀Q∈E,Prime Q)
    (T:Finset κ)(P:κ→EisIdeal)(j:EisIdeal)
    (hP:∀k∈T,Admissible (P k))(hj:∀k∈T,j∣P k)
    (hPE:∀k∈T,outside E (P k))
    (F:EisIdeals)(hF:∀I∈F,Admissible I)(hFE:∀I∈F,outside E I)
    (hsub:tupleColumns (originalOutside (originalSource Z r b) E) T P j⊆F)
    (η:EisIdeal→*ℂ)(hη:∀I,¬outside E I→η I=0)(a:κ→ℂ)(u:Eis) :
    let S := originalSource Z r b
    letI : ∀i:primePool F,⟮poolPrimary F i⟯.IsMaximal :=
      fun i=>by rw [poolPrimary_span F hF i];infer_instance
    (∑k∈T,a k*residualNormalizedPolynomial S (P k) j η (fun _=>1) W Z r z G u)=
      ((Z^(-(r+z-2*G)/2):ℝ):ℂ)*inputConjugateRow
        (poolPrimary F) (poolPrimary_good F hF) Finset.univ
        (elementCharacter η) (primaryGenerator j) 1 1
        (fun A=>∑k∈T,a k*(if residual (P k) j∣(∏i∈A,i.val) then
          residualOverlapWindow (P k) j W Z z G
            <| 𝒩 (∏i∈A,i.val)/Z^(r+z-2*G) else 0)) u := by
  intro S
  let : ∀i:primePool F,⟮poolPrimary F i⟯.IsMaximal :=
    fun i=>by rw [poolPrimary_span F hF i];infer_instance
  rw [input_finset_sum (poolPrimary F) <| poolPrimary_good F hF, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  rw [residual_excluded_forcing W Z r z G b hZ hW E hE (hP k hk) (hj k hk) (hPE k hk) F hF hFE
    (fun c hc=>hsub <| Finset.mem_biUnion.mpr ⟨k,hk,hc⟩) η hη u]
  ring

end OAI.SevenEighths.InverseInitialExcludedForcing

namespace OAI.SevenEighths.InverseInitialExcludedFourier
open scoped Classical FourierTransform ContDiff
open MeasureTheory FourierBridge CompletedGauss CanonicalQuadraticSieve ConcretePrimeRowBridge
open FirstCauchyArithmetic SecondPassArithmetic InverseMoment InverseInitialCommonLists
open InverseInitialCommonRatios InverseInitialCommonProfile InverseInitialCommonTuples
open InverseInitialOverlapFourier InverseInitialOverlapInputFourier InverseInitialRayAttachment
open InverseInitialArithmetic InverseInitialOverlap InverseInitialPoissonBridge
open InverseInitialKernelBridge InverseInitialEnergyCallerWindow InverseInitialCommonTransform
open InverseInitialExcludedPool InverseInitialExcludedForcing
variable {σ:Type*} [DecidableEq σ]

theorem original_tuples_excluded_fourier
    (W wFresh:ℝ→ℂ)(a₀ b₀:ℝ)(ha₀:0<a₀)
    (hs:Function.support W⊆Set.Icc a₀ b₀)(hW:ContDiff ℝ ∞ W)
    (E:EisIdeals)(hE:∀Q∈E,Prime Q)
    (I:Finset σ)(L:σ→EisIdeals)(hL:∀i∈I,∀P∈L i,Prime P)
    (a:σ→EisIdeal→ℂ)(j:EisIdeal)(hj0:j≠0)
    (hP:∀q∈I.pi L,Admissible (j*survivingProduct I q))
    (hcop:∀q∈I.pi L,Pairwise (Function.onFun IsCoprime fun i:I=>q i.val i.property))
    (hPE:∀q∈I.pi L,outside E (j*survivingProduct I q))
    (η:EisIdeal→*ℂ)(hη:∀c,¬outside E c→η c=0)(u:Eis)(Z r z G:ℝ)(hZ:0<Z)(ell lo hi:σ→ℝ)
    (hell:∑i∈I,ell i=z-G)(jlo jhi:ℝ)
    (hj:𝒩 j/Z^G∈Set.Icc jlo jhi)
    (ha:∀i∈I,∀q∈L i,a i q≠0→slotRatio Z ell i q∈Set.Icc (lo i) (hi i))
    (hFresh:∀(v:σ→ℝ)(yj yc:ℝ),(∀i∈I,v i∈Set.Icc (lo i) (hi i))→
      yj∈Set.Icc jlo jhi→0<yc→W (yj*yc/(∏i∈I,v i))≠0→wFresh yc=1)
    (F:EisIdeals)(hF:∀c∈F,Admissible c)(hFE:∀c∈F,outside E c)
    (hsub:tupleColumns (originalOutside (originalSource Z r b₀) E) (I.pi L)
      (j*survivingProduct I ·) j⊆F) :
    let S := originalSource Z r b₀
    let P := fun q:∀i∈I,EisIdeal=>j*survivingProduct I q
    letI : ∀i:primePool F,⟮poolPrimary F i⟯.IsMaximal :=
      fun i=>by rw [poolPrimary_span F hF i];infer_instance
    (∑q∈I.pi L,(∏i∈I.attach,a i.val (q i.val i.property))*
      residualNormalizedPolynomial S (P q) j η (fun _=>1) W Z r z G u)=
      ∫t:ℝ,density (CubicReflectionKernel.logSchwartz W a₀ b₀ ha₀ hs hW)
        (Real.log <| 𝒩 j/Z^G) t*
        (((Z^(-(r+z-2*G)/2):ℝ):ℂ)*inputConjugateRow
          (poolPrimary F) (poolPrimary_good F hF) Finset.univ
          (elementCharacter η) (primaryGenerator j) 1 1
          (initialTest (poolPrimary F)
            (primeMark I (fun i=>poolList F <| L i)
              fun i q=>a i q.val*logPhase (-t) (Real.log <| slotRatio Z ell i q.val))
            (childLogTest wFresh t) Z <| r+z-2*G) u) := by
  intro S P
  let : ∀i:primePool F,⟮poolPrimary F i⟯.IsMaximal :=
    fun i=>by rw [poolPrimary_span F hF i];infer_instance
  have hjpos : 0<𝒩 j/Z^G := by
    apply div_pos _ <| Real.rpow_pos_of_pos hZ G
    exact_mod_cast Nat.pos_of_ne_zero fun h=>hj0 <| Ideal.absNorm_eq_zero_iff.mp h
  let g := CubicReflectionKernel.logSchwartz W a₀ b₀ ha₀ hs hW
  let H := fun A t=>density g (Real.log <| 𝒩 j/Z^G) t*
    (primeMark I (fun i=>poolList F <| L i)
      (fun i q=>a i q.val*logPhase (-t) (Real.log <| slotRatio Z ell i q.val)) A*
      childLogTest wFresh t (𝒩 (∏i∈A,i.val)/Z^(r+z-2*G)))
  have hHi (A:Finset <| primePool F) : Integrable <| H A := by
    convert (common_profile_integrable g F I L a Z ell A
      (𝒩 j/Z^G) (𝒩 (∏i∈A,i.val)/Z^(r+z-2*G)) |>.const_mul
      <| wFresh <| 𝒩 (∏i∈A,i.val)/Z^(r+z-2*G)) using 1
    funext t
    dsimp [H,childLogTest]
    ring
  have hpoint (A:Finset <| primePool F) :
      (∑q∈I.pi L,(∏i∈I.attach,a i.val (q i.val i.property))*
        (if residual (P q) j∣(∏i∈A,i.val) then residualOverlapWindow (P q) j W Z z G
          <| 𝒩 (∏i∈A,i.val)/Z^(r+z-2*G) else 0))=∫t:ℝ,H A t := by
    dsimp only [P]
    simp_rw [actual_residual_product I _ j hj0,original_residual_window I _ j hj0 ell W Z r z G hZ hell]
    apply original_profile_point W wFresh a₀ b₀ ha₀ hs hW F I L hL a hcop Z hZ ell lo hi jlo jhi ha hFresh A
      (𝒩 j/Z^G) (𝒩 (∏i∈A,i.val)/Z^(r+z-2*G)) hj hjpos
    apply div_pos _ <| Real.rpow_pos_of_pos hZ _
    exact_mod_cast Nat.pos_of_ne_zero fun h=>InitialMeanSquare.poolProduct_admissible F hF A |>.1
      <| Ideal.absNorm_eq_zero_iff.mp h
  rw [original_tuples_excluded_input W Z r z G b₀ hZ (fun x hx=>hs hx |>.2) E hE
    (I.pi L) P j hP (fun q _=>dvd_mul_right j _) hPE F hF hFE hsub η hη (fun q=>∏i∈I.attach,a i.val (q i.val i.property)) u]
  change ((Z^(-(r+z-2*G)/2):ℝ):ℂ)*inputConjugateRow
    (poolPrimary F) (poolPrimary_good F hF) Finset.univ
    (elementCharacter η) (primaryGenerator j) 1 1
    (fun A=>∑q∈I.pi L,(∏i∈I.attach,a i.val (q i.val i.property))*
      (if residual (P q) j∣(∏i∈A,i.val) then residualOverlapWindow (P q) j W Z z G
        <| 𝒩 (∏i∈A,i.val)/Z^(r+z-2*G) else 0)) u = _
  rw [show (fun A:Finset <| primePool F=>∑q∈I.pi L,
    (∏i∈I.attach,a i.val (q i.val i.property))*
      (if residual (P q) j∣(∏i∈A,i.val) then residualOverlapWindow (P q) j W Z z G
        <| 𝒩 (∏i∈A,i.val)/Z^(r+z-2*G) else 0)) = (∫t:ℝ,H · t)
    from funext hpoint,
    input_integral (poolPrimary F) (poolPrimary_good F hF) Finset.univ
    (elementCharacter η) (primaryGenerator j) u H fun A _=>hHi A,←integral_const_mul]
  apply integral_congr_ae
  filter_upwards with t
  dsimp only [H]
  rw [initial_input_row (poolPrimary F) <| poolPrimary_good F hF,
    initial_input_row (poolPrimary F) <| poolPrimary_good F hF]
  unfold supportConjugateSum
  simp only [Finset.mul_sum,initialTest,InitialMeanSquare.poolPrimary_norm F hF]
  apply Finset.sum_congr rfl
  intro A hA
  ring

end OAI.SevenEighths.InverseInitialExcludedFourier
