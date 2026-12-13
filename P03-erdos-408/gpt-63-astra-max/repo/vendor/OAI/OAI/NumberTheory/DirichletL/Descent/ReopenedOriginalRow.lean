module

public import OAI.NumberTheory.DirichletL.Descent.GeneratorTransport

@[expose] public noncomputable section

namespace OAI.SevenEighths.InverseMoment
open scoped Classical
open ActualEisensteinCubic CompletedGauss

section
variable (Ψ : Eis →* ℂ) (W : ℝ → ℂ) (hW : HasCompactSupport W)
include hW

theorem marked_cube_inverse_finite_support (X : ℝ) (hX : 0 < X) (d : EisIdeal → ℂ) :
    Function.support (fun H : EisIdeal =>
      (UniqueFactorizationMonoid.moebius H : ℂ) * cubeWeight Ψ H *
        markedCompletedT Ψ W (X / 𝒩 H ^ 3) (fun A => d <| H^3*A)) |>.Finite := by
  apply (markedExpandedTerm_finite_support Ψ W hW X hX d |>.image (·.2.1)).subset
  intro H hH
  by_contra hn
  have hzero : ∀ I J, markedExpandedTerm Ψ W X d I H J = 0 := by
    intro I J
    by_contra hz
    exact hn ⟨(I, H, J), hz, rfl⟩
  apply hH
  dsimp only
  rw [weighted_markedCompletedT_reopen]
  simp only [hzero, tsum_zero]

variable (X H₀ : ℝ) (hX : 0 < X) (d : EisIdeal → ℂ)
include hX

theorem marked_large_cube_inner_reopen (I : EisIdeal) :
    (∑' H : EisIdeal,∑' J : EisIdeal,
      if H₀ ≤ 𝒩 H then markedExpandedTerm Ψ W X d I H J else 0) =
    ∑' B : EisIdeal,largeCubeCoefficient H₀ B*summand Ψ W X I B*d (I*B^3) := by
  let f := fun B =>
    columnWeight Ψ I/(Real.sqrt 𝒩 I : ℂ)*
      Vstar W (𝒩 I*𝒩 B^3/X)*d (I*B^3)
  have heq (H J : EisIdeal) :
      (UniqueFactorizationMonoid.moebius H : ℂ)*cubeWeight Ψ (H*J)*f (H*J)=markedExpandedTerm Ψ W X d I H J := by
    simp only [f,markedExpandedTerm,expandedTerm,map_mul,Nat.cast_mul,mul_pow,mul_assoc]
  have hp : Function.support (fun p : EisIdeal × EisIdeal => markedExpandedTerm Ψ W X d I p.1 p.2) |>.Finite := by
    change ((fun p : EisIdeal × EisIdeal => (I,p)) ⁻¹'
      Function.support (fun p : EisIdeal × EisIdeal × EisIdeal => markedExpandedTerm Ψ W X d p.1 p.2.1 p.2.2)).Finite
    exact Set.Finite.preimage (fun a _ b _ hab => Prod.mk.inj hab |>.2) <| markedExpandedTerm_finite_support Ψ W hW X hX d
  rw [show (∑' H : EisIdeal, ∑' J : EisIdeal,
      if H₀ ≤ 𝒩 H then markedExpandedTerm Ψ W X d I H J else 0)=
      ∑' B : EisIdeal,largeCubeCoefficient H₀ B*cubeWeight Ψ B*f B by simpa only [heq] using (large_cube_convolution H₀ (cubeWeight Ψ) (cubeWeight_zero Ψ) f <| by simpa only [heq] using hp)]
  apply tsum_congr
  intro B
  dsimp [f,summand]
  ring

theorem marked_large_cube_reopen :
    (∑' H : EisIdeal, if H₀ ≤ 𝒩 H then
      (UniqueFactorizationMonoid.moebius H : ℂ)*cubeWeight Ψ H*
        markedCompletedT Ψ W (X/𝒩 H^3) (fun A => d <| H^3*A) else 0) =
    ∑' I : EisIdeal,∑' B : EisIdeal,largeCubeCoefficient H₀ B*summand Ψ W X I B*d (I*B^3) := by
  let F : EisIdeal × EisIdeal × EisIdeal → ℂ := fun p =>
    if H₀ ≤ 𝒩 p.2.1 then markedExpandedTerm Ψ W X d p.1 p.2.1 p.2.2 else 0
  have hF : Summable F := summable_of_hasFiniteSupport
    <| markedExpandedTerm_finite_support Ψ W hW X hX d |>.subset <| by
      intro p hp
      by_contra hn
      have he : markedExpandedTerm Ψ W X d p.1 p.2.1 p.2.2=0 := not_ne_iff.mp hn
      exact hp <| by simp [F,he]
  let e : (EisIdeal × EisIdeal × EisIdeal) ≃ (EisIdeal × EisIdeal × EisIdeal) := {
    toFun := fun p => (p.2.1,p.1,p.2.2)
    invFun := fun p => (p.2.1,p.1,p.2.2)
    left_inv := by rintro ⟨I,H,J⟩;rfl
    right_inv := by rintro ⟨I,H,J⟩;rfl }
  have hswap : Summable fun p => F <| e p := e.summable_iff.mpr hF
  calc
    _ = ∑' H : EisIdeal,∑' I : EisIdeal,∑' J : EisIdeal,
        if H₀ ≤ 𝒩 H then markedExpandedTerm Ψ W X d I H J else 0 := by
      apply tsum_congr
      intro H
      by_cases h : H₀ ≤ 𝒩 H
      · simp only [ite_eq_left h,weighted_markedCompletedT_reopen]
      · simp only [ite_eq_right h,tsum_zero]
    _ = ∑' p : EisIdeal × EisIdeal × EisIdeal,F (e p) := by
      rw [hswap.tsum_prod]
      apply tsum_congr
      intro H
      exact hswap.prod_factor H |>.tsum_prod.symm
    _ = ∑' p : EisIdeal × EisIdeal × EisIdeal,F p := e.tsum_eq F
    _ = ∑' I : EisIdeal,∑' H : EisIdeal,∑' J : EisIdeal,
        if H₀ ≤ 𝒩 H then markedExpandedTerm Ψ W X d I H J else 0 := by
      rw [hF.tsum_prod]
      apply tsum_congr
      intro I
      exact hF.prod_factor I |>.tsum_prod
    _ = _ := tsum_congr <| marked_large_cube_inner_reopen Ψ W hW X H₀ hX d

theorem marked_completed_cube_inverse_split :
    (Real.sqrt X : ℂ)⁻¹*(∑' I : EisIdeal,columnWeight Ψ I*d I*W (𝒩 I/X)) =
    (∑' H : EisIdeal, if 𝒩 H<H₀ then
      (UniqueFactorizationMonoid.moebius H : ℂ)*cubeWeight Ψ H*
        markedCompletedT Ψ W (X/𝒩 H^3) (fun A => d <| H^3*A) else 0) +
    ∑' I : EisIdeal,∑' B : EisIdeal,largeCubeCoefficient H₀ B*summand Ψ W X I B*d (I*B^3) := by
  let f := fun H : EisIdeal => (UniqueFactorizationMonoid.moebius H : ℂ)*cubeWeight Ψ H*
    markedCompletedT Ψ W (X/𝒩 H^3) (fun A => d <| H^3*A)
  have hf := marked_cube_inverse_finite_support Ψ W hW X hX d
  have hs : Summable fun H : EisIdeal => if 𝒩 H<H₀ then f H else 0 :=
    summable_of_hasFiniteSupport <| hf.subset <| by
      intro H hH
      by_contra hn
      have he : f H=0 := not_ne_iff.mp hn
      exact hH <| by simp only [he,ite_self]
  have hl : Summable fun H : EisIdeal => if H₀ ≤ 𝒩 H then f H else 0 :=
    summable_of_hasFiniteSupport <| hf.subset <| by
      intro H hH
      by_contra hn
      have he : f H=0 := not_ne_iff.mp hn
      exact hH <| by simp only [he,ite_self]
  rw [marked_cube_inverse Ψ W hW X hX d,←marked_large_cube_reopen Ψ W hW X H₀ hX d]
  change (∑' H,f H)=(∑' H,if 𝒩 H<H₀ then f H else 0)+
    ∑' H,if H₀ ≤ 𝒩 H then f H else 0
  rw [← hs.tsum_add hl]
  apply tsum_congr
  intro H
  by_cases h : 𝒩 H<H₀
  · simp [h,not_le.mpr h]
  · simp [h,le_of_not_gt h]

end
open CanonicalRowCompletion ConcretePrimeRowBridge

theorem marked_large_cube_sum_comm (Ψ : Eis →* ℂ) (W : ℝ → ℂ)
    (hW : HasCompactSupport W) (X H₀ : ℝ) (hX : 0<X) (d : EisIdeal → ℂ) :
    (∑'I:EisIdeal,∑'B:EisIdeal,largeCubeCoefficient H₀ B*summand Ψ W X I B*d (I*B^3)) =
      ∑'B:EisIdeal,∑'I:EisIdeal,largeCubeCoefficient H₀ B*summand Ψ W X I B*d (I*B^3) := by
  let a : EisIdeal×EisIdeal → ℂ := fun p=>largeCubeCoefficient H₀ p.2*summand Ψ W X p.1 p.2*d (p.1*p.2^3)
  have hs : Summable a := summable_of_hasFiniteSupport <| completedT_finite_support Ψ W hW X hX |>.subset <| by
      intro p hp
      exact fun h=>hp <| by simp only [a,h,mul_zero,zero_mul]
  let e := Equiv.prodComm EisIdeal EisIdeal
  exact Eq.trans hs.tsum_prod.symm <| Eq.trans (e.tsum_eq a).symm (e.summable_iff.mpr hs).tsum_prod

theorem marked_large_cube_sum_finite (S : EisIdeals) (D : ℕ)
    (hSp : ∀P∈S,Prime P) (Ψ : Eis →* ℂ) (m f z : Eis) (hm : ∀P∈S,m∈P)
    (W : ℝ → ℂ) (hWc : HasCompactSupport W) (b X H₀ : ℝ) (hX : 0<X)
    (hW : ∀t,W t≠0 → t≤b) (hD : b*X ≤ D) (d : EisIdeal → ℂ) :
    (∑'I:EisIdeal,∑'B:EisIdeal,largeCubeCoefficient H₀ B*summand (rowTwist Ψ m f z) W X I B*d (I*B^3)) =
      ∑B∈outsideIdealsUpTo S D,largeCubeCoefficient H₀ B*
        ∑'I:EisIdeal,summand (rowTwist Ψ m f z) W X I B*d (I*B^3) := by
  rw [marked_large_cube_sum_comm _ W hWc X H₀ hX d]
  simp only [mul_assoc, tsum_mul_left]
  apply tsum_eq_sum
  intro B hB
  have hz : ∀I:EisIdeal,summand (rowTwist Ψ m f z) W X I B=0 := by
    intro I
    by_contra hn
    exact hB <| summand_cube_support S D hSp Ψ m f z hm W b X hX hW hD I B hn
  simp [*]

theorem marked_inner_completed_sum (Ψ : Eis →* ℂ) (W : ℝ → ℂ) (X : ℝ) (hX : 0<X)
    (B : EisIdeal) (hB : B≠0) (d : EisIdeal → ℂ) :
    (∑'I:EisIdeal,summand Ψ W X I B*d (I*B^3)) =
      cubeWeight Ψ B * (Real.sqrt <| X/𝒩 B^3:ℂ)⁻¹ *
        ∑'I:EisIdeal,columnWeight Ψ I * W (𝒩 I/(X/𝒩 B^3))*d (I*B^3) := by
  have hN := lt_of_lt_of_le zero_lt_one <| norm_at_least_one B hB
  have ht (I:EisIdeal) : summand Ψ W X I B =
      cubeWeight Ψ B * (Real.sqrt <| X/𝒩 B^3:ℂ)⁻¹ *
        (columnWeight Ψ I * W (𝒩 I/(X/𝒩 B^3))) := by
    have harg : 𝒩 I*𝒩 B^3/X =
        𝒩 I/(X/𝒩 B^3) := by
      rw [div_div_eq_mul_div]
    have hn := vstar_source_normalization Ψ W (X/𝒩 B^3) (div_pos hX <| pow_pos hN _) I
    calc
      _ = cubeWeight Ψ B * (columnWeight Ψ I/(Real.sqrt 𝒩 I:ℂ) *
          Vstar W (𝒩 I/(X/𝒩 B^3))) := by
        rw [summand,harg]
        ring
      _ = _ := by rw [hn]; ring
  simp_rw [ht]
  simp only [mul_assoc, tsum_mul_left]

open CanonicalQuadraticSieve SecondPassArithmetic FirstPassCubeLabels

theorem marked_selected_column_sum (F : EisIdeals)
    (hF : ∀I∈F,CanonicalQuadraticSieve.Admissible I)
    (Ψ : Eis →* ℂ) (m f z : Eis) (W : ℕ → ℂ) (d : EisIdeal → ℂ) :
    let p := CanonicalQuadraticSieve.poolPrimary F
    let hp := CanonicalQuadraticSieve.poolPrimary_ne_zero F hF
    letI : ∀i:ConcretePrimeRowBridge.primePool F,⟮p i⟯.IsMaximal :=
      fun i=>by rw [CanonicalQuadraticSieve.poolPrimary_span F hF i]; infer_instance
    let hcop := CanonicalQuadraticSieve.poolPrimary_coprime F hF
    let hg := CanonicalQuadraticSieve.poolPrimary_good F hF
    (∑I∈F,columnWeight (rowTwist Ψ m f z) I * W (Ideal.absNorm I)*d I) =
      ∑S∈(Finset.univ:Finset (ConcretePrimeRowBridge.primePool F)).powerset,
        canonicalSourceCoefficient p hp hcop hg Ψ m f (fun T=>InitialMeanSquare.selectedIdealTest F W T*d (∏i∈T,i.val)) S *
          finiteSquarefreeRow (spans p) hg S z := by
  dsimp only
  let : ∀i:ConcretePrimeRowBridge.primePool F,
      ⟮CanonicalQuadraticSieve.poolPrimary F i⟯.IsMaximal :=
    fun i=>by rw [CanonicalQuadraticSieve.poolPrimary_span F hF i]; infer_instance
  rw [InitialMeanSquare.sum_selected_ideals F fun I hI=>hF I hI |>.2.1]
  apply Finset.sum_congr rfl
  intro S hS
  have hspan : ⟮∏i∈S,CanonicalQuadraticSieve.poolPrimary F i⟯ = ∏i∈S,i.val := by
    rw [FiniteGaussPhase.span_finset_prod]
    exact Finset.prod_congr rfl fun i _=>CanonicalQuadraticSieve.poolPrimary_span F hF i
  have hpr (i:ConcretePrimeRowBridge.primePool F) :=
    primaryPrime_spec i.val (CanonicalQuadraticSieve.poolPrimary_ne_zero F hF i) |>.2.2.2
  have h := columnWeight_finset (CanonicalQuadraticSieve.poolPrimary F)
    (CanonicalQuadraticSieve.poolPrimary_ne_zero F hF)
    (CanonicalQuadraticSieve.poolPrimary_coprime F hF)
    (CanonicalQuadraticSieve.poolPrimary_good F hF) hpr S Ψ m f z
    fun T=>InitialMeanSquare.selectedIdealTest F W T*d (∏i∈T,i.val)
  rw [hspan] at h
  rw [←h]
  unfold InitialMeanSquare.selectedIdealTest
  split_ifs <;> simp ; ring

section
variable (S : EisIdeals) (D : ℕ) (hbad : fixedBadPrimes⊆S) (hSp : ∀ P∈S,Prime P)
  (Ψ : Eis →* ℂ) (m f z : Eis) (hm : ∀ P∈S,m∈P) (W : ℝ → ℂ) (b X : ℝ) (hX : 0<X)
  (hW : ∀ t,W t≠0 → t≤b) (hD : b*X≤D) (d : EisIdeal → ℂ)
include hSp hX hW hD

include hm in
theorem marked_weighted_column_tsum_eq :
    (∑' I:EisIdeal,columnWeight (rowTwist Ψ m f z) I*W (𝒩 I/X)*d I) =
      ∑ I∈InitialMeanSquare.outsideSquarefreeIdeals S D,
        columnWeight (rowTwist Ψ m f z) I*W (𝒩 I/X)*d I := by
  apply tsum_eq_sum
  intro I hI
  rw [show columnWeight (rowTwist Ψ m f z) I*W (𝒩 I/X)=0 by
    by_contra hn
    exact hI <| weighted_column_support S D hSp Ψ m f z hm W b X hX hW hD hn,zero_mul]

theorem marked_complete_pool_eq_global :
    let F := InitialMeanSquare.outsideSquarefreeIdeals S D
    let hF := InitialMeanSquare.outsideSquarefree_admissible S D hbad
    letI : ∀ i:primePool F,⟮poolPrimary F i⟯.IsMaximal :=
      fun i=>by rw [poolPrimary_span F hF i];infer_instance
    fixedChildRow (poolPrimary F) (poolPrimary_ne_zero F hF) (poolPrimary_coprime F hF)
      (poolPrimary_good F hF) Finset.univ Ψ m
      (fun T=>W (primeProductNorm (poolPrimary F) T/X)*d (∏i∈T,i.val)) f z =
    ∑' I:EisIdeal,columnWeight (rowTwist Ψ (m*excludedGenerator S) f z) I*
      W (𝒩 I/X)*d I := by
  let F := InitialMeanSquare.outsideSquarefreeIdeals S D
  have hF := InitialMeanSquare.outsideSquarefree_admissible S D hbad
  let : ∀ i:primePool F,⟮poolPrimary F i⟯.IsMaximal :=
    fun i=>by rw [poolPrimary_span F hF i];infer_instance
  dsimp only
  symm
  rw [marked_weighted_column_tsum_eq S D hSp Ψ (m*excludedGenerator S) f z
    (fun P hP=>P.mul_mem_left m <| excludedGenerator_mem S hP) W b X hX hW hD d]
  have he := marked_selected_column_sum F hF Ψ (m*excludedGenerator S) f z (fun n=>W <| n/X) d
  dsimp only at he
  rw [he]
  unfold fixedChildRow
  apply Finset.sum_congr rfl
  intro T hT
  rw [canonicalSourceCoefficient_fixed_mask _ _ _ _ Ψ m (excludedGenerator S) f _ T
    <| outside_pool_fixed_mask S D hbad hSp T]
  have ht := InitialMeanSquare.selectedIdealTest_outside S D hbad hSp W b X hX hW hD T
  simp only [canonicalSourceCoefficient,secondChildColumn]
  rw [ht]
  ring

end

def indexedIdealMark {ι σ : Type*} [DecidableEq ι] [DecidableEq σ]
    (primes : ι→Ideal Eis) (slots : Finset σ) (lists : σ→Finset ι) (a : σ→ι→ℂ)
    (I : Ideal Eis) : ℂ :=
  ∏j∈slots,∑i∈lists j,if primes i∣I then a j i else 0

theorem complete_pool_mark {σ : Type*} [DecidableEq σ]
    (F : Finset (Ideal Eis)) (hF : ∀ I∈F,Admissible I)
    (slots : Finset σ) (lists : σ→Finset (primePool F)) (a : σ→primePool F→ℂ)
    (T : Finset (primePool F)) :
    indexedIdealMark (fun i:primePool F=>i.val) slots lists a (∏i∈T,i.val) =
      primeMark slots lists a T := by
  let : ∀ i:primePool F,(Ideal.span {poolPrimary F i}).IsMaximal :=
    fun i=>by rw [poolPrimary_span F hF i];infer_instance
  have hinj : Function.Injective (fun i:primePool F=>Ideal.span {poolPrimary F i}) := by
    intro i j h
    dsimp only at h
    rw [poolPrimary_span F hF i,poolPrimary_span F hF j] at h
    exact Subtype.ext h
  have he := reopened_whole_mark_divisibility (poolPrimary F) hinj slots lists a T 0
  simp only [Finsupp.support_zero,Finset.union_empty,primeProduct,Finset.prod_empty,
    Ideal.span_singleton_one,←Ideal.one_eq_top,one_pow,mul_one] at he
  have hspan : Ideal.span {∏i∈T,poolPrimary F i}=∏i∈T,i.val := by
    rw [FiniteGaussPhase.span_finset_prod]
    exact Finset.prod_congr rfl (fun i _=>poolPrimary_span F hF i)
  rw [hspan] at he
  simpa only [indexedIdealMark,poolPrimary_span F hF] using he.symm

theorem finiteCanonicalMarkedRow_complete_global {σ : Type*} [DecidableEq σ]
    (S : Finset (Ideal Eis)) (D : ℕ) (hbad : fixedBadPrimes⊆S) (hSp : ∀ P∈S,Prime P)
    (Ψ : Eis →* ℂ) (m f z : Eis) (W : ℝ→ℂ) (b X : ℝ) (hX : 0<X)
    (hW : ∀ t,W t≠0→t≤b) (hD : b*X≤D)
    (slots : Finset σ)
    (lists : σ→Finset (primePool (InitialMeanSquare.outsideSquarefreeIdeals S D)))
    (a : σ→primePool (InitialMeanSquare.outsideSquarefreeIdeals S D)→ℂ) :
    let F := InitialMeanSquare.outsideSquarefreeIdeals S D
    let hF := InitialMeanSquare.outsideSquarefree_admissible S D hbad
    letI : ∀ i:primePool F,(Ideal.span {poolPrimary F i}).IsMaximal :=
      fun i=>by rw [poolPrimary_span F hF i];infer_instance
    finiteCanonicalMarkedRow (poolPrimary F) (poolPrimary_ne_zero F hF)
      (poolPrimary_coprime F hF) (poolPrimary_good F hF) Finset.univ Ψ m f z slots lists a W X =
    ∑' I:Ideal Eis,columnWeight (rowTwist Ψ (m*excludedGenerator S) f z) I*
      indexedIdealMark (fun i:primePool F=>i.val) slots lists a I*W ((Ideal.absNorm I:ℝ)/X) := by
  let F := InitialMeanSquare.outsideSquarefreeIdeals S D
  have hF := InitialMeanSquare.outsideSquarefree_admissible S D hbad
  let : ∀ i:primePool F,(Ideal.span {poolPrimary F i}).IsMaximal :=
    fun i=>by rw [poolPrimary_span F hF i];infer_instance
  dsimp only
  have he := marked_complete_pool_eq_global S D hbad hSp Ψ m f z W b X hX hW hD
    (indexedIdealMark (fun i:primePool F=>i.val) slots lists a)
  dsimp only at he
  have hmark : (fun T:Finset (primePool F)=>W (primeProductNorm (poolPrimary F) T/X)*
      indexedIdealMark (fun i:primePool F=>i.val) slots lists a (∏i∈T,i.val)) =
      (fun T=>primeMark slots lists a T*W (primeProductNorm (poolPrimary F) T/X)) := by
    funext T
    rw [complete_pool_mark F hF slots lists a T,mul_comm]
  rw [hmark] at he
  unfold finiteCanonicalMarkedRow
  calc
    _ = _ := he
    _ = _ := tsum_congr (fun I=>by ring)

def outsideCanonicalMarkedRow {σ : Type*} [DecidableEq σ]
    (S : EisIdeals) (D : ℕ) (hbad : fixedBadPrimes⊆S)
    (Ψ : Eis →* ℂ) (m f z : Eis) (slots : Finset σ)
    (lists : σ→Finset (primePool <| InitialMeanSquare.outsideSquarefreeIdeals S D))
    (a : σ→primePool (InitialMeanSquare.outsideSquarefreeIdeals S D)→ℂ)
    (W : ℝ→ℂ) (X : ℝ) : ℂ :=
  let F := InitialMeanSquare.outsideSquarefreeIdeals S D
  let hF := InitialMeanSquare.outsideSquarefree_admissible S D hbad
  letI : ∀ i:primePool F,⟮poolPrimary F i⟯.IsMaximal :=
    fun i=>by rw [poolPrimary_span F hF i];infer_instance
  finiteCanonicalMarkedRow (poolPrimary F) (poolPrimary_ne_zero F hF)
    (poolPrimary_coprime F hF) (poolPrimary_good F hF) Finset.univ Ψ m f z slots lists a W X

section
variable {σ : Type*} [DecidableEq σ] (S : EisIdeals) (D : ℕ) (hbad : fixedBadPrimes⊆S)
  (hSp : ∀ P∈S,Prime P) (Ψ : Eis →* ℂ) (m f z : Eis) (W : ℝ→ℂ) (hWc : HasCompactSupport W)
  (b X H₀ : ℝ) (hX : 0<X) (hW : ∀ t,W t≠0→t≤b) (hD : b*X≤D) (slots : Finset σ)
  (lists : σ→Finset (primePool <| InitialMeanSquare.outsideSquarefreeIdeals S D))
  (a : σ→primePool (InitialMeanSquare.outsideSquarefreeIdeals S D)→ℂ)
include hSp hWc hX hW hD

theorem outsideCanonicalMarkedRow_cube_split :
    let Ψrow := rowTwist Ψ (m*excludedGenerator S) f z
    let mark := indexedIdealMark (fun i:primePool <| InitialMeanSquare.outsideSquarefreeIdeals S D=>i.val) slots lists a
    (Real.sqrt X:ℂ)⁻¹*outsideCanonicalMarkedRow S D hbad Ψ m f z slots lists a W X =
      (∑' H:EisIdeal,if 𝒩 H<H₀ then
        (UniqueFactorizationMonoid.moebius H:ℂ)*cubeWeight Ψrow H*
          markedCompletedT Ψrow W (X/𝒩 H^3) (fun I=>mark <| H^3*I) else 0) +
      ∑ B∈outsideIdealsUpTo S D,largeCubeCoefficient H₀ B*
        ∑' I:EisIdeal,summand Ψrow W X I B*mark (I*B^3) := by
  dsimp only
  unfold outsideCanonicalMarkedRow
  rw [finiteCanonicalMarkedRow_complete_global S D hbad hSp Ψ m f z W b X hX hW hD,
    marked_completed_cube_inverse_split _ W hWc X H₀ hX,
    marked_large_cube_sum_finite S D hSp Ψ (m*excludedGenerator S) f z
    (fun P hP=>P.mul_mem_left m <| excludedGenerator_mem S hP) W hWc b X H₀ hX hW hD]

theorem outsideCanonicalMarkedRow_reopened :
    let Ψrow := rowTwist Ψ (m*excludedGenerator S) f z
    let mark := indexedIdealMark (fun i:primePool <| InitialMeanSquare.outsideSquarefreeIdeals S D=>i.val) slots lists a
    (Real.sqrt X:ℂ)⁻¹*outsideCanonicalMarkedRow S D hbad Ψ m f z slots lists a W X =
      (∑' H:EisIdeal,if 𝒩 H<H₀ then
        (UniqueFactorizationMonoid.moebius H:ℂ)*cubeWeight Ψrow H*
          markedCompletedT Ψrow W (X/𝒩 H^3) (fun I=>mark <| H^3*I) else 0) +
      ∑ B∈outsideIdealsUpTo S D,
        largeCubeCoefficient H₀ B*cubeWeight Ψrow B*
          (Real.sqrt <| X/𝒩 B^3:ℂ)⁻¹*
        ∑' I:EisIdeal,columnWeight Ψrow I*W (𝒩 I/(X/𝒩 B^3))*mark (I*B^3) := by
  rw [outsideCanonicalMarkedRow_cube_split S D hbad hSp Ψ m f z W hWc b X H₀ hX hW hD]
  dsimp only
  congr 1
  apply Finset.sum_congr rfl
  intro B hB
  rw [marked_inner_completed_sum _ W X hX B <| outsideIdealsUpTo_ne_bot S D B hB]
  ring

end

theorem complete_pool_whole_cube_mark {σ : Type*} [DecidableEq σ]
    (F : EisIdeals) (hF : ∀ I∈F,Admissible I)
    (slots : Finset σ) (lists : σ→Finset (primePool F)) (a : σ→primePool F→ℂ)
    (T : Finset <| primePool F) (v : primePool F→₀ℕ) :
    indexedIdealMark (fun i:primePool F=>i.val) slots lists a
      ((∏i∈T,i.val)*cubeIdeal F v^3) = primeMark slots lists a (T∪v.support) := by
  let : ∀ i:primePool F,⟮poolPrimary F i⟯.IsMaximal :=
    fun i=>by rw [poolPrimary_span F hF i];infer_instance
  have hinj : Function.Injective fun i:primePool F=>⟮poolPrimary F i⟯ := by
    intro i j h
    dsimp only at h
    rw [poolPrimary_span F hF i,poolPrimary_span F hF j] at h
    exact Subtype.ext h
  have he := reopened_whole_mark_divisibility (poolPrimary F) hinj slots lists a T v
  have hspan : ⟮∏i∈T,poolPrimary F i⟯=∏i∈T,i.val := by
    rw [FiniteGaussPhase.span_finset_prod]
    exact Finset.prod_congr rfl fun i _=>poolPrimary_span F hF i
  rw [hspan,cubeIdeal_eq_primeProduct_span F hF v] at he
  simpa only [indexedIdealMark,poolPrimary_span F hF] using he.symm

variable {σ : Type*} [DecidableEq σ] (S : EisIdeals) (D : ℕ)

section
variable (hbad : fixedBadPrimes⊆S) (hSp : ∀ P∈S,Prime P)
  (Q : Finset (primePool (InitialMeanSquare.outsideSquarefreeIdeals S D)→₀ℕ)) (Ψ : Eis→*ℂ)
  (m f z : Eis) (W : ℝ→ℂ)

include hSp in
theorem reopened_marked_global_column (b X : ℝ) (hb : 0≤b) (hX : 0<X)
    (hW : ∀ t,W t≠0→t≤b) (hD : b*X≤D)
    (slots : Finset σ)
    (lists : σ→Finset (primePool <| InitialMeanSquare.outsideSquarefreeIdeals S D))
    (a : σ→primePool (InitialMeanSquare.outsideSquarefreeIdeals S D)→ℂ)
    (v : primePool (InitialMeanSquare.outsideSquarefreeIdeals S D)→₀ℕ) :
    let F := InitialMeanSquare.outsideSquarefreeIdeals S D
    let hF := InitialMeanSquare.outsideSquarefree_admissible S D hbad
    letI : ∀ i:primePool F,⟮poolPrimary F i⟯.IsMaximal :=
      fun i=>by rw [poolPrimary_span F hF i];infer_instance
    let Y := X/𝒩 (cubeIdeal F v)^3
    (∑' I:EisIdeal,columnWeight (rowTwist Ψ (m*excludedGenerator S) f z) I*W (𝒩 I/Y)*
      indexedIdealMark (fun i:primePool F=>i.val) slots lists a (I*cubeIdeal F v^3)) =
    fixedChildRow (poolPrimary F) (poolPrimary_ne_zero F hF) (poolPrimary_coprime F hF)
      (poolPrimary_good F hF) Finset.univ Ψ m
      (fun T=>primeMark slots lists a (T∪v.support)*W (primeProductNorm (poolPrimary F) T/Y)) f z := by
  let F := InitialMeanSquare.outsideSquarefreeIdeals S D
  have hF := InitialMeanSquare.outsideSquarefree_admissible S D hbad
  let : ∀ i:primePool F,⟮poolPrimary F i⟯.IsMaximal :=
    fun i=>by rw [poolPrimary_span F hF i];infer_instance
  let Y := X/𝒩 (cubeIdeal F v)^3
  have hN := norm_at_least_one (cubeIdeal F v) <| cubeIdeal_ne_zero F v
  have hY : 0<Y := by dsimp [Y];positivity
  have hYD : b*Y≤D := mul_le_mul_of_nonneg_left
    (div_le_self hX.le <| one_le_pow₀ hN) hb |>.trans hD
  have he := marked_complete_pool_eq_global S D hbad hSp Ψ m f z W b Y hY hW hYD
    fun I=>indexedIdealMark (fun i:primePool F=>i.val) slots lists a <| I*cubeIdeal F v^3
  dsimp only at he ⊢
  rw [←he]
  congr 1
  funext T
  rw [complete_pool_whole_cube_mark F hF slots lists a T v,mul_comm]

def markedReopenedCubeBin (X H₀ : ℝ)
    (slots : Finset σ)
    (lists : σ→Finset (primePool <| InitialMeanSquare.outsideSquarefreeIdeals S D))
    (a : σ→primePool (InitialMeanSquare.outsideSquarefreeIdeals S D)→ℂ) : ℂ :=
  let F := InitialMeanSquare.outsideSquarefreeIdeals S D
  let Ψrow := rowTwist Ψ (m*excludedGenerator S) f z
  ∑ v∈Q,largeCubeCoefficient H₀ (cubeIdeal F v)*cubeWeight Ψrow (cubeIdeal F v)*
    (Real.sqrt <| X/𝒩 (cubeIdeal F v)^3:ℂ)⁻¹*
    ∑' I:EisIdeal,columnWeight Ψrow I*W (𝒩 I/(X/𝒩 (cubeIdeal F v)^3))*
      indexedIdealMark (fun i:primePool F=>i.val) slots lists a (I*cubeIdeal F v^3)

end

theorem original_marked_split_to_bins (hbad : fixedBadPrimes⊆S) (hSp : ∀ P∈S,Prime P)
    (Ψ : Eis→*ℂ) (m f z : Eis) (W : ℝ→ℂ) (hWc : HasCompactSupport W)
    (b X H₀ : ℝ) (hX : 0<X) (hW : ∀ t,W t≠0→t≤b) (hD : b*X≤D)
    (slots : Finset σ)
    (lists : σ→Finset (primePool <| InitialMeanSquare.outsideSquarefreeIdeals S D))
    (a : σ→primePool (InitialMeanSquare.outsideSquarefreeIdeals S D)→ℂ) :
    let F := InitialMeanSquare.outsideSquarefreeIdeals S D
    let Ψrow := rowTwist Ψ (m*excludedGenerator S) f z
    let mark := indexedIdealMark (fun i:primePool F=>i.val) slots lists a
    (Real.sqrt X:ℂ)⁻¹*outsideCanonicalMarkedRow S D hbad Ψ m f z slots lists a W X =
      (∑' H:EisIdeal,if 𝒩 H<H₀ then
        (UniqueFactorizationMonoid.moebius H:ℂ)*cubeWeight Ψrow H*
          markedCompletedT Ψrow W (X/𝒩 H^3) (fun I=>mark <| H^3*I) else 0) +
      markedReopenedCubeBin S D (outsideIdealsUpTo S D |>.image <| cubeIndex F) Ψ m f z W X H₀ slots lists a := by
  rw [outsideCanonicalMarkedRow_reopened S D hbad hSp Ψ m f z W hWc b X H₀ hX hW hD]
  dsimp only
  rw [sum_outside_cubeIndex S D]
  rfl

end OAI.SevenEighths.InverseMoment
