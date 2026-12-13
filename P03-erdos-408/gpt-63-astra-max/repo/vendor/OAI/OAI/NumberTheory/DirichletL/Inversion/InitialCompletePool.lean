module

public import OAI.NumberTheory.DirichletL.Inversion.InitialCommonProfile
public import OAI.NumberTheory.DirichletL.Inversion.InitialOverlapSource

@[expose] public noncomputable section

namespace OAI.SevenEighths.InverseInitialCommonCutoff
open scoped Classical
open InverseInitialCommonProfile InverseInitialCommonRatios InverseInitialOverlapIdealFourier
open InverseInitialOverlapSource
variable {σ:Type*} [DecidableEq σ]

variable (I:Finset σ) (L:σ→EisIdeals) (a:σ→EisIdeal→ℂ)

def tupleProfile (Z:ℝ)(ell:σ→ℝ)(W:ℝ→ℂ)(yj yc:ℝ)(c:EisIdeal) : ℂ :=
  ∑q∈I.pi L,(∏i∈I.attach,a i.val (q i.val i.property))*
    (if survivingProduct I q∣c then
      W <| yj*yc/(∏i∈I.attach,slotRatio Z ell i.val (q i.val i.property)) else 0)

variable (hcop:∀q∈I.pi L,Pairwise (Function.onFun IsCoprime fun i:I=>q i.val i.property)) (Z:ℝ)
include hcop

theorem tupleProfile_gates (ell:σ→ℝ)(W:ℝ→ℂ)(yj yc:ℝ)(c:EisIdeal) :
    tupleProfile I L a Z ell W yj yc c=
      ∑q∈I.pi L,
        (∏i∈I.attach,if q i.val i.property∈activeIndices id I L c then a i.val <| q i.val i.property else 0)*
          W (yj*yc/(∏i∈I.attach,slotRatio Z ell i.val (q i.val i.property))) := by
  apply Finset.sum_congr rfl
  intro q hq
  have hg : (∏i∈I.attach,if q i.val i.property∈activeIndices id I L c then a i.val <| q i.val i.property else 0)=
      if survivingProduct I q∣c then ∏i∈I.attach,a i.val (q i.val i.property) else 0 := by
    calc
      _ = ∏i∈I.attach,if q i.val i.property∣c then a i.val <| q i.val i.property else 0 := by
        apply Finset.prod_congr rfl
        intro i hi
        simp only [activeIndices_mem id I L _ i.property <| Finset.mem_pi.mp hq i.val i.property,id_eq]
      _ = _ := by
        convert! tuple_gate_product id I a q c (hcop q hq) using 1
  rw [hg]
  split_ifs <;> simp

theorem tupleProfile_insert_fresh (ell lo hi:σ→ℝ)(W wFresh:ℝ→ℂ)(a₀ b₀ jlo jhi:ℝ)
    (hs:Function.support W⊆Set.Icc a₀ b₀)
    (ha:∀i∈I,∀q∈L i,a i q≠0→slotRatio Z ell i q∈Set.Icc (lo i) (hi i))
    (hFresh:∀(v:σ→ℝ)(yj yc:ℝ),(∀i∈I,v i∈Set.Icc (lo i) (hi i))→
      yj∈Set.Icc jlo jhi→0<yc→W (yj*yc/(∏i∈I,v i))≠0→wFresh yc=1)
    (yj yc:ℝ)(hj:yj∈Set.Icc jlo jhi)(hc:0<yc)(c:EisIdeal) :
    wFresh yc*tupleProfile I L a Z ell W yj yc c=tupleProfile I L a Z ell W yj yc c := by
  rw [tupleProfile_gates I L a hcop]
  apply insert_original_fresh <;> assumption

end OAI.SevenEighths.InverseInitialCommonCutoff

namespace OAI.SevenEighths.InverseInitialCommonTransform
open scoped Classical ContDiff
open MeasureTheory FourierBridge ConcretePrimeRowBridge InverseMoment InverseInitialCommonLists
open InverseInitialCommonProfile InverseInitialCommonCutoff InverseInitialOverlapFourier
variable {σ:Type*} [DecidableEq σ]

theorem original_profile_point
    (W wFresh:ℝ→ℂ)(a₀ b₀:ℝ)(ha₀:0<a₀)
    (hs:Function.support W⊆Set.Icc a₀ b₀)(hW:ContDiff ℝ ∞ W)
    (F:EisIdeals)(I:Finset σ)(L:σ→EisIdeals)
    (hL:∀i∈I,∀P∈L i,Prime P)(a:σ→EisIdeal→ℂ)
    (hcop:∀q∈I.pi L,Pairwise (Function.onFun IsCoprime fun i:I=>q i.val i.property))
    (Z:ℝ)(hZ:0<Z)(ell lo hi:σ→ℝ)(jlo jhi:ℝ)
    (ha:∀i∈I,∀q∈L i,a i q≠0→slotRatio Z ell i q∈Set.Icc (lo i) (hi i))
    (hFresh:∀(v:σ→ℝ)(yj yc:ℝ),(∀i∈I,v i∈Set.Icc (lo i) (hi i))→
      yj∈Set.Icc jlo jhi→0<yc→W (yj*yc/(∏i∈I,v i))≠0→wFresh yc=1)
    (A:Finset <| primePool F)(yj yc:ℝ)(hj:yj∈Set.Icc jlo jhi)(hjpos:0<yj)(hc:0<yc) :
    tupleProfile I L a Z ell W yj yc (∏i∈A,i.val)=
      ∫t:ℝ,density (CubicReflectionKernel.logSchwartz W a₀ b₀ ha₀ hs hW) (Real.log yj) t*
        (primeMark I (fun i=>poolList F <| L i)
          (fun i q=>a i q.val*logPhase (-t) (Real.log <| slotRatio Z ell i q.val)) A*
          childLogTest wFresh t yc) := by
  have he := common_profile_separation W a₀ b₀ ha₀ hs hW F I L hL a hcop Z hZ ell A yj yc hjpos hc
  rw [←tupleProfile_insert_fresh I L a hcop Z ell lo hi W wFresh a₀ b₀ jlo jhi hs ha hFresh yj yc hj hc <| ∏i∈A,i.val]
  unfold tupleProfile
  rw [he,←integral_const_mul]
  apply integral_congr_ae
  filter_upwards with t
  unfold childLogTest
  ring

end OAI.SevenEighths.InverseInitialCommonTransform

namespace OAI.SevenEighths.InverseInitialLargePool
open scoped Classical
open ActualEisensteinCubic CompletedGauss CanonicalQuadraticSieve ConcretePrimeRowBridge
open FirstCauchyArithmetic SecondPassArithmetic UniqueFactorizationMonoid CanonicalRowCompletion
open InverseInitialOverlap InverseInitialPoissonBridge InverseInitialKernelBridge
open InverseInitialRayAttachment InverseInitialArithmetic

theorem selected_conjugate_row_supported (F : EisIdeals)
    (hF : ∀ I ∈ F,Admissible I) (j : EisIdeal) (hj : Admissible j)
    (η : EisIdeal →* ℂ) (H : EisIdeal → ℂ)
    (hcop : ∀ I ∈ F,H I≠0→IsCoprime I j) (u : Eis) :
    let : ∀ i : primePool F,⟮poolPrimary F i⟯.IsMaximal :=
      fun i => by rw [poolPrimary_span F hF i]; infer_instance
    (∑ I ∈ F,(moebius I : ℂ)*η I*H I*star (idealRowHom u I)) =
      inputConjugateRow (poolPrimary F) (poolPrimary_good F hF) Finset.univ
        (elementCharacter η) (primaryGenerator j) 1 1
        (fun A => if (∏ i ∈ A,i.val)∈F then H <| ∏ i ∈ A,i.val else 0) u := by
  let : ∀ i : primePool F,⟮poolPrimary F i⟯.IsMaximal :=
    fun i => by rw [poolPrimary_span F hF i]; infer_instance
  dsimp only
  rw [InitialMeanSquare.sum_selected_ideals F fun I hI => hF I hI |>.2.1,
    initial_input_row (poolPrimary F) <| poolPrimary_good F hF]
  unfold supportConjugateSum
  apply Finset.sum_congr rfl
  intro A hA
  dsimp only
  rw [elementCharacter_product]
  simp only [show spans (poolPrimary F) = fun i => i.val from funext (poolPrimary_span F hF), poolPrimary_span F hF]
  by_cases hAF : (∏ i ∈ A,i.val)∈F
  · simp only [hAF,ite_true]
    by_cases hh:H (∏i∈A,i.val)=0
    · simp only [hh,mul_zero,zero_mul]
    rw [selected_mask F j hj A <| hcop _ hAF hh,mul_one, idealRowHom_eq_idealSexticRow F hF hAF]
    simp only [supportMobius,idealSexticRow,InitialMeanSquare.pool_support_product]
    ring
  · simp [*]

theorem residual_eq_large_input
    (S F : EisIdeals) {P j : EisIdeal}
    (hP : Admissible P) (hj : j∣P) (hF : ∀I∈F,Admissible I)
    (hsub : columns S P j⊆F)
    (η : EisIdeal→*ℂ) (a : EisIdeal→ℂ) (W : ℝ→ℂ)
    (Z r z G : ℝ) (u : Eis) :
    letI : ∀i:primePool F,⟮poolPrimary F i⟯.IsMaximal :=
      fun i=>by rw [poolPrimary_span F hF i];infer_instance
    residualNormalizedPolynomial S P j η a W Z r z G u =
      ((Z^(-(r+z-2*G)/2):ℝ):ℂ)*inputConjugateRow
        (poolPrimary F) (poolPrimary_good F hF) Finset.univ
        (elementCharacter η) (primaryGenerator j) 1 1
        (fun A=>if (∏i∈A,i.val)∈columns S P j then
          a (reconstruct P j <| ∏i∈A,i.val)*residualOverlapWindow P j W Z z G
            (𝒩 (∏i∈A,i.val)/Z^(r+z-2*G)) else 0) u := by
  let H := fun c=>if c∈columns S P j then
    a (reconstruct P j c)*residualOverlapWindow P j W Z z G
      (𝒩 c/Z^(r+z-2*G)) else 0
  have he : (∑c∈columns S P j,
      overlapResidualCoefficient P j η a W Z r z G c*star (CanonicalRowCompletion.idealRowHom u c))=
      ∑c∈F,(moebius c:ℂ)*η c*H c*star (CanonicalRowCompletion.idealRowHom u c) := by
    conv_rhs => arg 2;ext c;dsimp only [H];simp only [mul_ite,mul_zero,ite_mul,zero_mul]
    rw [←Finset.sum_filter,show F.filter (fun c=>c∈columns S P j)=columns S P j by
      ext c
      simp only [Finset.mem_filter]
      exact and_iff_right_of_imp fun h=>hsub h]
    apply Finset.sum_congr rfl
    intro c hc
    rw [overlapCoefficient_residual]
    unfold bareOverlapCoefficient
    ring
  unfold residualNormalizedPolynomial
  have hcH : ∀I∈F,H I≠0→IsCoprime I j := by
    intro I hIF hHI
    by_cases hi:I∈columns S P j
    · exact mem_columns hP.2.1 hj |>.mp hi |>.2.1
    · grind
  rw [he,selected_conjugate_row_supported F hF j (admissible_of_dvd hP hj) η H hcH u]
  apply congrArg fun v =>((Z^(-(r+z-2*G)/2):ℝ):ℂ)*v
  congr 1
  funext A
  grind

end OAI.SevenEighths.InverseInitialLargePool

namespace OAI.SevenEighths.InverseInitialCompletePool
open scoped Classical
open CanonicalQuadraticSieve InverseInitialOverlap

theorem original_column_norm_bound (S:EisIdeals){P j c:EisIdeal}
    (hP:Admissible P)(hj:j∣P)(hc:c∈columns S P j) :
    c.absNorm≤S.sup Ideal.absNorm*P.absNorm := by
  obtain ⟨hcs,hcj,hres,hnS⟩ := mem_columns hP.2.1 hj |>.mp hc
  have hn := norm_reconstruct hres
  have hjpos := Nat.one_le_iff_ne_zero.mpr
    fun h=>admissible_of_dvd hP hj |>.1 <| Ideal.absNorm_eq_zero_iff.mp h
  exact le_trans (Nat.le_mul_of_pos_left _ hjpos) <| le_of_eq_of_le hn.symm <| Nat.mul_le_mul (Finset.le_sup hnS) <| Nat.le_of_dvd
      (Nat.pos_of_ne_zero fun h=>hP.1 <| Ideal.absNorm_eq_zero_iff.mp h)
      <| map_dvd Ideal.absNorm <| idealQuotient_dvd hj

end OAI.SevenEighths.InverseInitialCompletePool
