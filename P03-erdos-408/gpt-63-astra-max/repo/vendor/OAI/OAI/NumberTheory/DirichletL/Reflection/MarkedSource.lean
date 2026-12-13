module

public import OAI.NumberTheory.DirichletL.Reflection.UpperThreshold

@[expose] public noncomputable section

namespace OAI.SevenEighths.InverseReflectedPhase

section
open scoped Classical

lemma maximal_coprime_of_not_dvd (P J : EisIdeal) [P.IsMaximal] (h : ¬P∣J) : IsCoprime P J := by
  rw [Ideal.isCoprime_iff_codisjoint]
  apply (Ideal.isMaximal_def.mp (inferInstance : P.IsMaximal) |>.not_le_iff_codisjoint).mp
  exact fun hle => h <| Ideal.dvd_iff_le.mpr hle

end

section
open scoped Classical
open CompletedGauss CanonicalQuadraticSieve CanonicalRowCompletion InverseMoment

theorem markedCompletedT_twist_congr_primary (Ψ Φ : Eis→*ℂ)
    (h : ∀ n : Eis, λ₀^2∣n-1 → Ψ n=Φ n) (W : ℝ→ℂ) (X : ℝ) (d : EisIdeal→ℂ) :
    markedCompletedT Ψ W X d=markedCompletedT Φ W X d := by
  unfold markedCompletedT
  apply tsum_congr
  intro I
  apply tsum_congr
  intro J
  rw [summand,summand,columnWeight_congr_primary Ψ Φ h,cubeWeight_congr_primary Ψ Φ h]

theorem actual_marked_row_fixed_factor {m f z : Eis} (D : GoodMaskRowData m f z)
    (Ψ : Eis→*ℂ) (Q : EisIdeal) (hmLam : λ₀∣m) (hm2 : (2:Eis)∣m)
    (W : ℝ→ℂ) (X : ℝ) (d : EisIdeal→ℂ) :
    markedCompletedT (rowTwist Ψ m f z) W X d=
      markedCompletedT (D.fixedFactor Ψ Q*freePrimeRow D.movingIdeal D.movingSupported
        (Q*⟮(72:Eis)⟯)) W X d :=
by
  apply markedCompletedT_twist_congr_primary
  intro n hn
  apply D.row_primary <;> assumption

def freePrimeFamily (I Q : EisIdeal) (hI : Supported I) : PrimeFamily <| FreePrimeIndex I Q where
  ideal P := P.val.val
  maximal _P := inferInstance
  good P := supported_factors_good I hI P.val.val (Multiset.mem_toFinset.mp P.val.property) |>.2.1

def markedSumSlots {ι σ : Type*} [Fintype ι] [Fintype σ] : Finset (ι⊕σ) :=
  Finset.univ.filter fun x => x.isRight

lemma actual_sextic_power_congr (P Q : EisIdeal) [P.IsMaximal] [Q.IsMaximal]
    (hP : λ₀∉P) (hQ : λ₀∉Q) (hPQ : P=Q) (j : ℕ) (n : Eis) :
    (actualSextic P hP^j) (Ideal.Quotient.mk P n)=
      (actualSextic Q hQ^j) (Ideal.Quotient.mk Q n) := by
  subst Q
  rfl

lemma unmarked_sum_twist {ι σ : Type*} [Fintype ι] [Fintype σ]
    (G : PrimeFamily ι) (S : PrimeFamily σ) (j : ι→ℕ) (n : Eis) :
    unmarkedSexticTwist (G.sum S).generator (G.sum S).generator_good
      (Sum.elim j fun _ => 0) markedSumSlots n =
    ∏ i, (actualSextic (G.ideal i) (G.good i)^j i) (Ideal.Quotient.mk _ n) := by
  let : DecidableEq (ι⊕σ) := Classical.decEq _
  have hset : (Finset.univ : Finset (ι⊕σ))\markedSumSlots = Finset.univ.filter (fun x => x.isLeft) := by
    ext x
    cases x <;> simp [markedSumSlots]
  unfold unmarkedSexticTwist
  change (∏ i∈Finset.univ\markedSumSlots, _) = _
  rw [hset,Finset.prod_filter,Fintype.prod_sum_type]
  simp only [Sum.isLeft_inl,Sum.isLeft_inr,Bool.false_eq_true,ite_false,ite_true,
    Finset.prod_const_one,mul_one,Sum.elim_inl]
  apply Finset.prod_congr rfl
  intro i hi
  exact actual_sextic_power_congr _ _ (G.sum S |>.generator_good <| Sum.inl i) (G.good i)
    (G.sum S |>.generator_span <| Sum.inl i) (j i) n

theorem free_row_eq_joined_unmarked {σ : Type*} [Fintype σ]
    (I Q : EisIdeal) (hI : Supported I) (S : PrimeFamily σ) :
    freePrimeRow I hI Q =
      unmarkedSexticTwist (freePrimeFamily I Q hI |>.sum S).generator
        (freePrimeFamily I Q hI |>.sum S).generator_good
        (Sum.elim ((UniqueFactorizationMonoid.normalizedFactors I).count ·.val.val%6)
          fun _ => 0) markedSumSlots := by
  ext n
  rw [unmarked_sum_twist]
  rfl

end

section
open scoped Classical
open CompletedGauss CanonicalQuadraticSieve CanonicalRowCompletion InverseMoment

lemma freePrimeRow_zero_at_prime (I Q : EisIdeal) (hI : Supported I)
    (P : FreePrimeIndex I Q) (n : Eis) (hn : n∈P.val.val) : freePrimeRow I hI Q n=0 := by
  unfold freePrimeRow
  apply Finset.prod_eq_zero <| Finset.mem_univ P
  rw [Ideal.Quotient.eq_zero_iff_mem.mpr hn,MulChar.map_zero]

lemma primaryGenerator_mem_of_ideal_dvd (P A : EisIdeal) (hPA : P∣A) : primaryGenerator A∈P := by
  by_cases hz : primaryGenerator A=0
  · rw [hz]
    exact Ideal.zero_mem _
  have ha0 : primaryGenerator A∈⟮primaryGenerator A⟯ := Ideal.subset_span <| by simp
  exact Ideal.dvd_iff_le.mp hPA <| primaryGenerator_spec A hz |>.1.le ha0

variable {σ : Type*} [Fintype σ] (I Q : EisIdeal) (hI : Supported I) (S : PrimeFamily σ)
  (P : FreePrimeIndex I Q) (i : σ) (heq : S.ideal i=P.val.val)
include heq

lemma free_row_whole_mark_overlap (A : EisIdeal) :
    freePrimeRow I hI Q (primaryGenerator A)*
      (∏ j, if S.ideal j∣A then (1:ℂ) else 0)=0 := by
  by_cases hd : S.ideal i∣A
  · have hn := primaryGenerator_mem_of_ideal_dvd (S.ideal i) A hd
    rw [heq] at hn
    rw [freePrimeRow_zero_at_prime I Q hI P _ hn,zero_mul]
  · rw [show (∏ j, if S.ideal j∣A then (1:ℂ) else 0)=0 by
        apply Finset.prod_eq_zero <| Finset.mem_univ i
        rw [ite_eq_right hd],mul_zero]

theorem markedCompletedT_free_overlap_zero (φ : Eis→*ℂ) (W : ℝ→ℂ) (X : ℝ) :
    markedCompletedT (φ*freePrimeRow I hI Q) W X
      (∏ j, if S.ideal j∣· then (1:ℂ) else 0)=0 := by
  unfold markedCompletedT
  calc
    _ = ∑' n : EisIdeal, ∑' b : EisIdeal, (0:ℂ) := by
      apply tsum_congr
      intro n
      apply tsum_congr
      intro b
      rw [mul_comm φ <| freePrimeRow I hI Q,summand_mul_fixed_twist]
      rw [← show primaryGenerator (n*b^3)=primaryGenerator n*primaryGenerator b^3 by
        rw [primaryGenerator_mul,show primaryGenerator (b^3)=primaryGenerator b^3 from map_pow primaryGeneratorHom b 3]]
      have hz := free_row_whole_mark_overlap I Q hI S P i heq <| n*b^3
      grind
    _ = 0 := by simp

end
open scoped Classical
open CanonicalQuadraticSieve CanonicalRowCompletion InverseMoment

lemma joined_whole_prime_mark {ι σ : Type*} [Fintype ι] [Fintype σ]
    (G : PrimeFamily ι) (S : PrimeFamily σ) (A : EisIdeal) :
    (∏ i∈(markedSumSlots : Finset (ι⊕σ)),
      if ⟮(G.sum S).generator i⟯∣A then (1:ℂ) else 0)=
      ∏ i, if S.ideal i∣A then (1:ℂ) else 0 := by
  unfold markedSumSlots
  rw [Finset.prod_filter,Fintype.prod_sum_type]
  simp only [Sum.isRight_inl,Sum.isRight_inr,Bool.false_eq_true,ite_false,ite_true,
    Finset.prod_const_one,one_mul]
  apply Finset.prod_congr rfl
  intro i hi
  rw [G.sum S |>.generator_span]
  rfl

variable {σ : Type*} [Fintype σ]

theorem actual_marked_row_eq_joined
    {m f z : Eis} (D : GoodMaskRowData m f z) (S : PrimeFamily σ)
    (Ψ : Eis→*ℂ) (Q : EisIdeal) (hmLam : λ₀∣m) (hm2 : (2:Eis)∣m)
    (W : ℝ→ℂ) (X : ℝ) :
    let Q₀ := Q*⟮(72:Eis)⟯
    let G := freePrimeFamily D.movingIdeal Q₀ D.movingSupported |>.sum S
    let j := Sum.elim
      ((UniqueFactorizationMonoid.normalizedFactors D.movingIdeal).count ·.val.val%6) fun _ => 0
    markedCompletedT (rowTwist Ψ m f z) W X (∏ i, if S.ideal i∣· then (1:ℂ) else 0)=
      markedCompletedT (D.fixedFactor Ψ Q*unmarkedSexticTwist G.generator G.generator_good j markedSumSlots)
        W X (∏ i∈markedSumSlots, if ⟮G.generator i⟯∣· then (1:ℂ) else 0) := by
  dsimp only
  rw [actual_marked_row_fixed_factor D Ψ Q hmLam hm2,
    free_row_eq_joined_unmarked D.movingIdeal (Q*⟮(72:Eis)⟯) D.movingSupported S]
  congr 1
  funext A
  exact joined_whole_prime_mark (freePrimeFamily D.movingIdeal (Q*⟮(72:Eis)⟯) D.movingSupported) S A |>.symm

lemma joined_free_pairwise
    (I Q : EisIdeal) (hI : Supported I) (S : PrimeFamily σ)
    (hS : Pairwise <| Function.onFun IsCoprime S.ideal)
    (hdis : ∀ P : FreePrimeIndex I Q, ∀ i, S.ideal i≠P.val.val) :
    Pairwise <| Function.onFun IsCoprime (freePrimeFamily I Q hI |>.sum S).ideal := by
  apply PrimeFamily.sum_pairwise (freePrimeFamily I Q hI) S
  · exact freePrimeIndex_pairwise_coprime I Q
  · exact hS
  · intro P i
    exact Ideal.isCoprime_of_isMaximal (hdis P i).symm

end OAI.SevenEighths.InverseReflectedPhase

namespace OAI.SevenEighths.InverseReflectedPhase.PrimeFamily
open scoped Classical ContDiff
open CubicEisenstein
variable {ι : Type*} (P : PrimeFamily ι)

lemma generator_prime (i : ι) : Prime <| P.generator i :=
  Ideal.span_singleton_prime (P.generator_ne_zero i) |>.mp inferInstance

def restrict (A : Finset ι) : PrimeFamily A where
  ideal i := P.ideal i.val
  maximal i := P.maximal i.val
  good i := P.good i.val

lemma restrict_pairwise (hP : Pairwise <| Function.onFun IsCoprime P.ideal) (A : Finset ι) :
    Pairwise <| Function.onFun IsCoprime (P.restrict A).ideal := fun i k hik => hP fun h => hik <| Subtype.ext h

def activeControlled [Fintype ι]
    (hP : Pairwise <| Function.onFun IsCoprime P.ideal)
    (c : Eis) (G : ∀ h : Eis⧸⟮c⟯, FixedFourierGeometry c h)
    (N : Eis) (hN : ∀ h, (9:Eis)*(G h).c0∣N)
    (hNp : ∀ i, IsCoprime ⟮N⟯ <| P.ideal i)
    (h : Eis⧸⟮c⟯) (A : Finset ι) :
    ControlledStratumArithmetic (fun i : A => P.generator i.val) N (G h).a0 (G h).c0 (G h).mode :=
  Classical.choice <| P.restrict A |>.exists_controlled N (G h).a0 (G h).c0 (G h).mode
    (G h).denominator_ne_zero (hN h) (G h).primary (G h).coprime
    (P.restrict_pairwise hP A) fun i => hNp i.val

end OAI.SevenEighths.InverseReflectedPhase.PrimeFamily
