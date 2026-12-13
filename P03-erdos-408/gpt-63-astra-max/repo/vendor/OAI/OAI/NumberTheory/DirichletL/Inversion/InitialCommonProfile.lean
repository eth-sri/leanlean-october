module

public import OAI.NumberTheory.DirichletL.Descent.ReopenedOriginalRow
public import OAI.NumberTheory.DirichletL.Inversion.InitialExcludedEnergy

@[expose] public noncomputable section

namespace OAI.SevenEighths.InverseInitialOverlapIdealFourier
open scoped Classical ContDiff
open InverseMoment
variable {σ ι : Type*} [DecidableEq σ] [DecidableEq ι]

variable (primes : ι→EisIdeal) (I : Finset σ)

section
variable (L : σ→Finset ι)

def activeIndices
    (c : EisIdeal) : Finset ι := I.biUnion L |>.filter fun p=>primes p∣c

omit [DecidableEq σ] in
theorem activeIndices_mem
    (c : EisIdeal) {i : σ} (hi : i∈I) {p : ι} (hp : p∈L i) :
    p∈activeIndices primes I L c ↔ primes p∣c := by
  simp only [activeIndices,Finset.mem_filter]
  exact and_iff_right <| Finset.mem_biUnion.mpr ⟨i,hi,hp⟩

theorem indexed_mark_active (a : σ→ι→ℂ) (c : EisIdeal) :
    indexedIdealMark primes I L a c=primeMark I L a (activeIndices primes I L c) := by
  unfold indexedIdealMark primeMark primeSlot
  apply Finset.prod_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro p hp
  simp only [activeIndices_mem primes I L c hi hp]

end

omit [DecidableEq σ] [DecidableEq ι] in
theorem tuple_gate_product (a : σ→ι→ℂ) (p : ∀i∈I,ι) (c : EisIdeal)
    (hc : Pairwise <| Function.onFun IsCoprime fun i:I=>primes <| p i.val i.property) :
    (∏i∈I.attach,if primes (p i.val i.property)∣c then a i.val <| p i.val i.property else 0)=
      if (∏i∈I.attach,primes (p i.val i.property))∣c then
        ∏i∈I.attach,a i.val (p i.val i.property) else 0 := by
  by_cases h : (∏i∈I.attach,primes (p i.val i.property))∣c
  · rw [ite_eq_left h]
    apply Finset.prod_congr rfl
    intro i hi
    exact ite_eq_left <| Finset.dvd_prod_of_mem (fun i:I=>primes <| p i.val i.property) hi |>.trans h
  · rw [ite_eq_right h]
    have hn : ∃i:I,¬primes (p i.val i.property)∣c := by
      by_contra hn
      push Not at hn
      apply h
      exact Finset.prod_dvd_of_coprime (hc.set_pairwise _) fun i _=>hn i
    obtain ⟨i,hi⟩ := hn
    exact Finset.prod_eq_zero (Finset.mem_attach _ i) <| ite_eq_right hi

end OAI.SevenEighths.InverseInitialOverlapIdealFourier

namespace OAI.SevenEighths.InverseInitialEnergyCallerSelector
open scoped Classical
open ActualEisensteinCubic CompletedGauss CanonicalQuadraticSieve ConcretePrimeRowBridge

theorem mask_nonzero_coprime (F : EisIdeals) (j : EisIdeal) (hj : Admissible j)
    (A : Finset <| primePool F)
    (hm : rowCoprimeMask (fun i : primePool F=>i.val) A (primaryGenerator j)≠0) :
    IsCoprime (∏ i∈A,i.val) j := by
  have hspan := primaryGenerator_spec j (primaryGenerator_admissible j hj) |>.1
  apply IsCoprime.prod_left
  intro i hi
  apply Ideal.isCoprime_iff_sup_eq.mpr
  by_contra htop
  have hmem : primaryGenerator j∈i.val := by
    rw [Ideal.IsMaximal.eq_of_le (inferInstance : i.val.IsMaximal) htop
      <| show (i.val : EisIdeal) ≤ (i.val : EisIdeal) ⊔ j from le_sup_left]
    apply (show j ≤ (i.val : EisIdeal) ⊔ j from le_sup_right)
    have hjmem : primaryGenerator j ∈ ⟮primaryGenerator j⟯ :=
      Ideal.subset_span <| Set.mem_singleton _
    rw [hspan] at hjmem
    exact hjmem
  apply hm
  exact ite_eq_left ⟨i,hi,hmem⟩

end OAI.SevenEighths.InverseInitialEnergyCallerSelector

namespace OAI.SevenEighths.InverseInitialEnergyCallerWindow
open scoped Classical
open CanonicalQuadraticSieve ConcretePrimeRowBridge SevenEighths.InverseInitialOverlap
open SevenEighths.InverseInitialKernelBridge

section
variable (Z r b : ℝ)

def originalSource : EisIdeals :=
  idealsUpTo ⌈Z^r*b⌉₊ |>.filter Supported

theorem originalSource_supported :
    ∀n∈originalSource Z r b,Squarefree n→Supported n := fun n hn _ => Finset.mem_filter.mp hn |>.2

end

variable (W : ℝ→ℂ)

theorem residual_window_eq {P j c : EisIdeal}
    (hP : Squarefree P) (hj : j∣P) (hc : residual P j∣c)
    (Z r z G : ℝ) (hZ : 0<Z) :
    residualOverlapWindow P j W Z z G (𝒩 c/Z^(r+z-2*G)) =
      W (𝒩 (reconstruct P j c)/Z^r) := by
  unfold residualOverlapWindow
  rw [←scaled_cutoff_argument hP hj hc hZ r z G]

theorem reconstructed_mem_originalSource (Z r z G b : ℝ) (hZ : 0<Z) (hW : ∀x,W x≠0→x≤b)
    {P j c : EisIdeal} (hP : Admissible P) (hj : j∣P)
    (hc : Admissible c) (hPc : residual P j∣c)
    (hlive : residualOverlapWindow P j W Z z G (𝒩 c/Z^(r+z-2*G))≠0) :
    reconstruct P j c∈originalSource Z r b := by
  have hs : Supported <| reconstruct P j c :=
    supported_mul_iff _ _ |>.mpr
      ⟨admissible_supported <| admissible_of_dvd hP hj,
        admissible_supported <| admissible_of_dvd hc <| idealQuotient_dvd hPc⟩
  apply Finset.mem_filter.mpr
  refine ⟨InverseInitialRawDictionary.finite_source_cover W (Z^r) b
    (Real.rpow_pos_of_pos hZ r) hW _ hs.1 ?_,hs⟩
  rwa [residual_window_eq W hP.2.1 hj hPc Z r z G hZ] at hlive

end OAI.SevenEighths.InverseInitialEnergyCallerWindow

namespace OAI.SevenEighths.InverseInitialCommonForcing
open scoped Classical
open ActualEisensteinCubic CompletedGauss CanonicalQuadraticSieve ConcretePrimeRowBridge
open InverseInitialOverlap InverseInitialKernelBridge InverseInitialEnergyCallerWindow
open InverseInitialEnergyCallerSelector

theorem common_selector_window
    (W:ℝ→ℂ)(Z r z G b:ℝ)(hZ:0<Z)(hW:∀x,W x≠0→x≤b)
    {P j:EisIdeal}(hP:Admissible P)(hj:j∣P)
    (F:EisIdeals)(hF:∀I∈F,Admissible I)(A:Finset <| primePool F) :
    (if (∏i∈A,i.val)∈columns (originalSource Z r b) P j then
      residualOverlapWindow P j W Z z G <| 𝒩 (∏i∈A,i.val)/Z^(r+z-2*G) else 0)*
      rowCoprimeMask (fun i:primePool F=>i.val) A (primaryGenerator j) =
    (if residual P j∣(∏i∈A,i.val) then
      residualOverlapWindow P j W Z z G <| 𝒩 (∏i∈A,i.val)/Z^(r+z-2*G) else 0)*
      rowCoprimeMask (fun i:primePool F=>i.val) A (primaryGenerator j) := by
  by_cases hm : rowCoprimeMask (fun i:primePool F=>i.val) A (primaryGenerator j)=0
  · simp only [hm,mul_zero]
  by_cases hw : residualOverlapWindow P j W Z z G (𝒩 (∏i∈A,i.val)/Z^(r+z-2*G))=0
  · simp only [hw,ite_self,zero_mul]
  have hA := InitialMeanSquare.poolProduct_admissible F hF A
  have hcop := mask_nonzero_coprime F j (admissible_of_dvd hP hj) A hm
  by_cases hd : residual P j∣(∏i∈A,i.val)
  · have hmem := mem_columns hP.2.1 hj |>.mpr ⟨hA.2.1,hcop,hd,
      reconstructed_mem_originalSource W Z r z G b hZ hW hP hj hA hd hw⟩
    simp only [hd,hmem,ite_true]
  · have hn : (∏i∈A,i.val)∉columns (originalSource Z r b) P j :=
      fun h=>hd (mem_columns hP.2.1 hj |>.mp h).2.2.1
    simp only [hd,hn,ite_false]

end OAI.SevenEighths.InverseInitialCommonForcing

namespace OAI.SevenEighths.InverseInitialCommonTuples
open scoped Classical
open ConcretePrimeRowBridge FirstCauchyArithmetic SecondPassArithmetic InverseInitialOverlap
open InverseInitialArithmetic
variable {κ ι : Type*} [DecidableEq ι]

theorem input_finset_sum (p:ι→Eis) [MaximalSpans p]
    (hg:∀i,goodLambda∉⟮p i⟯)(F:Finset ι)(Ψ:Eis→*ℂ)(j u:Eis)
    (T:Finset κ)(a:κ→ℂ)(H:κ→Finset ι→ℂ) :
    inputConjugateRow p hg F Ψ j 1 1 (∑k∈T,a k*H k ·) u=
      ∑k∈T,a k*inputConjugateRow p hg F Ψ j 1 1 (H k) u := by
  simp_rw [initial_input_row p hg]
  unfold supportConjugateSum
  simp only [Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k hk
  apply Finset.sum_congr rfl
  intro A hA
  ring

def tupleColumns (S:EisIdeals)(T:Finset κ)(P:κ→EisIdeal)(j:EisIdeal) :
    EisIdeals := T.biUnion fun k=>columns S (P k) j

end OAI.SevenEighths.InverseInitialCommonTuples

namespace OAI.SevenEighths.InverseInitialCommonLists
open scoped Classical
open ConcretePrimeRowBridge InverseMoment
variable {σ:Type*} [DecidableEq σ]

def poolList (F:EisIdeals)(L:EisIdeals) : Finset <| primePool F :=
  Finset.univ.filter fun i=>i.val∈L

section
variable (F L:EisIdeals) (hL:∀P∈L,Prime P) (a:EisIdeal→ℂ) (A:Finset <| primePool F)
include hL

theorem dividing_list_image :
    (poolList F L |>.filter (·∈A)).image Subtype.val=
      L.filter (·∣∏i∈A,i.val) := by
  ext P
  constructor
  · intro h
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨hiL,hiA⟩ := Finset.mem_filter.mp hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mp hiL |>.2,Finset.dvd_prod_of_mem _ hiA⟩
  · intro h
    obtain ⟨hPL,hd⟩ := Finset.mem_filter.mp h
    obtain ⟨i,hi,hd⟩ := (hL P hPL).dvd_finsetProd_iff (fun i:primePool F=>i.val) |>.mp hd
    have he := prime_dvd_prime_iff_eq (hL P hPL) (Ideal.prime_of_isPrime (NeZero.ne i.val) inferInstance) |>.mp hd
    refine Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨?_,hi⟩,he.symm⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,he ▸ hPL⟩

theorem original_ideal_slot :
    (∑P∈L,if P∣∏i∈A,i.val then a P else 0)=
      primeSlot (poolList F L) (fun i=>a i.val) A := by
  rw [←Finset.sum_filter,←dividing_list_image F L hL A,
    Finset.sum_image fun i _ j _ h=>Subtype.val_injective h]
  simp only [primeSlot,←Finset.sum_filter]

end

theorem original_ideal_mark (F:EisIdeals)(I:Finset σ)
    (L:σ→EisIdeals)(hL:∀i∈I,∀P∈L i,Prime P)
    (a:σ→EisIdeal→ℂ)(A:Finset <| primePool F) :
    indexedIdealMark id I L a (∏i∈A,i.val)=
      primeMark I (fun i=>poolList F <| L i) (fun i q=>a i q.val) A := by
  unfold indexedIdealMark primeMark
  apply Finset.prod_congr rfl
  intro i hi
  exact original_ideal_slot F (L i) (hL i hi) (a i) A

end OAI.SevenEighths.InverseInitialCommonLists

namespace OAI.SevenEighths.InverseInitialCommonRatios
open scoped Classical
open InverseInitialOverlap InverseInitialKernelBridge
variable {σ:Type*} [DecidableEq σ]

variable (I:Finset σ) (q:∀i∈I,EisIdeal)

def survivingProduct : EisIdeal :=
  ∏i∈I.attach,q i.val i.property

variable (j:EisIdeal) (hj:j≠0)
include hj

omit [DecidableEq σ] in
theorem actual_residual_product : residual (j*survivingProduct I q) j=survivingProduct I q :=
  quotient_mul_cancel hj

variable (ell:σ→ℝ)

omit [DecidableEq σ] in
theorem residual_ratio_product (Z z G:ℝ)(hZ:0<Z)
    (hell:∑i∈I,ell i=z-G) :
    𝒩 (residual (j*survivingProduct I q) j)/Z^(z-G)=
      ∏i∈I.attach,𝒩 (q i.val i.property)/Z^ell i.val := by
  rw [actual_residual_product I q j hj,Finset.prod_div_distrib]
  have hp : (∏i∈I.attach,Z^ell i.val)=Z^(z-G) := by
    rw [←Real.rpow_sum_of_pos hZ, Finset.sum_attach,hell]
  rw [hp]
  congr 1
  simp only [survivingProduct,map_prod,Nat.cast_prod]

omit [DecidableEq σ] in
theorem original_residual_window (W:ℝ→ℂ)(Z r z G:ℝ)(hZ:0<Z)
    (hell:∑i∈I,ell i=z-G)(c:EisIdeal) :
    residualOverlapWindow (j*survivingProduct I q) j W Z z G
      (𝒩 c/Z^(r+z-2*G))=
      W (𝒩 j/Z^G*(𝒩 c/Z^(r+z-2*G))/
        (∏i∈I.attach,𝒩 (q i.val i.property)/Z^ell i.val)) := by
  unfold residualOverlapWindow
  rw [residual_ratio_product I q j hj ell Z z G hZ hell]

end OAI.SevenEighths.InverseInitialCommonRatios

namespace OAI.SevenEighths.InverseInitialCommonProfile
open scoped Classical SchwartzMap ContDiff
open MeasureTheory FourierBridge ConcretePrimeRowBridge InverseMoment InverseInitialCommonLists
open InverseInitialCommonRatios InverseInitialOverlapFourier InverseInitialOverlapIdealFourier
variable {σ:Type*} [DecidableEq σ]

section
variable (Z:ℝ) (hZ:0<Z) (ell:σ→ℝ) (i:σ)

def slotRatio (P:EisIdeal) : ℝ := 𝒩 P/Z^ell i

include hZ in
omit [DecidableEq σ] in
theorem slotRatio_pos {P:EisIdeal}(hP:Prime P) :
    0<slotRatio Z ell i P := by
  apply div_pos _ <| Real.rpow_pos_of_pos hZ _
  exact_mod_cast Nat.pos_of_ne_zero fun h=>hP.ne_zero <| Ideal.absNorm_eq_zero_iff.mp h

end

variable (W:ℝ→ℂ) (a₀ b₀:ℝ) (ha₀:0<a₀) (hs:Function.support W⊆Set.Icc a₀ b₀) (hW:ContDiff ℝ ∞ W)
  (g:𝒮ℂ) (F:EisIdeals) (I:Finset σ) (L:σ→EisIdeals)
  (hL:∀i∈I,∀P∈L i,Prime P) (a:σ→EisIdeal→ℂ)
  (hcop:∀q∈I.pi L,Pairwise (Function.onFun IsCoprime
    fun i:I=>q i.val i.property)) (Z:ℝ)
  (hZ:0<Z) (ell:σ→ℝ) (A:Finset <| primePool F) (yj yc:ℝ)

include hL hcop hZ in
theorem common_profile_separation (hj:0<yj)(hc:0<yc) :
    (∑q∈I.pi L,(∏i∈I.attach,a i.val (q i.val i.property))*
      (if survivingProduct I q∣(∏i∈A,i.val) then
        W <| yj*yc/(∏i∈I.attach,slotRatio Z ell i.val (q i.val i.property)) else 0)) =
      ∫t:ℝ,density (CubicReflectionKernel.logSchwartz W a₀ b₀ ha₀ hs hW)
        (Real.log yj) t*logPhase t (Real.log yc)*
        primeMark I (fun i=>poolList F <| L i)
          (fun i q=>a i q.val*logPhase (-t) (Real.log <| slotRatio Z ell i q.val)) A := by
  have hm (t:ℝ) : primeMark I (fun i=>poolList F <| L i)
      (fun i q=>a i q.val*logPhase (-t) (Real.log <| slotRatio Z ell i q.val)) A =
      primeMark I L (fun i P=>a i P*logPhase (-t) (Real.log <| slotRatio Z ell i P))
        (activeIndices id I L <| ∏i∈A,i.val) :=
    original_ideal_mark F I L hL
      (fun i P=>a i P*logPhase (-t) (Real.log <| slotRatio Z ell i P)) A |>.symm.trans
      <| indexed_mark_active id I L _ _
  simp_rw [hm]
  rw [←actual_overlap_separation W a₀ b₀ ha₀ hs hW I L a (slotRatio Z ell)
    (fun i hi P hP=>slotRatio_pos Z hZ ell i <| hL i hi P hP)
    (activeIndices id I L <| ∏i∈A,i.val) yj yc hj hc]
  apply Finset.sum_congr rfl
  intro q hq
  have hprod : (∏i∈I.attach,if q i.val i.property∈activeIndices id I L (∏i∈A,i.val)
      then a i.val <| q i.val i.property else 0)=
      if survivingProduct I q∣(∏i∈A,i.val) then
        ∏i∈I.attach,a i.val (q i.val i.property) else 0 := by
    calc
      _ = ∏i∈I.attach,if q i.val i.property∣(∏i∈A,i.val) then a i.val <| q i.val i.property else 0 := by
        apply Finset.prod_congr rfl
        intro i hi
        simp only [activeIndices_mem id I L _ i.property <| Finset.mem_pi.mp hq i.val i.property,id_eq]
      _ = _ := by
        convert! tuple_gate_product id I a q (∏i∈A,i.val) (hcop q hq) using 1
  rw [hprod]
  split_ifs <;> simp

theorem common_profile_integrable :
    Integrable fun t:ℝ=>density g (Real.log yj) t*logPhase t (Real.log yc)*
      primeMark I (fun i=>poolList F <| L i)
        (fun i q=>a i q.val*logPhase (-t) (Real.log <| slotRatio Z ell i q.val)) A :=
  overlap_mode_integrable g I (fun i=>poolList F <| L i) (fun i q=>a i q.val)
    (fun i q=>Real.log <| slotRatio Z ell i q.val) A (Real.log yj) <| Real.log yc

end OAI.SevenEighths.InverseInitialCommonProfile
