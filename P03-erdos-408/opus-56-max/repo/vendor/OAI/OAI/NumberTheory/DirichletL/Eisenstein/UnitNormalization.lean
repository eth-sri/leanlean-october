module

public import OAI.NumberTheory.DirichletL.Eisenstein.FredholmAlternative

@[expose] public noncomputable section

namespace OAI

open MulChar Filter Asymptotics MeasureTheory Finset Complex ActualEisensteinCubic ShortDraftLatticeCount ConcreteTraceCRT Ideal NumberField UniqueFactorizationMonoid Set

open scoped Classical

namespace CanonicalUnitEuler

open CanonicalRowCompletion

open ConcreteTraceCRT (eisEmbedding)

section
variable (u : ActualEisensteinCubic.Oˣ)

lemma unit_sixth_exponent_mul (a b) (ha : a%6=1) (hb : b%6=1) :
    u.val^((a*b-1)/6)=u.val^((a-1)/6)*u.val^((b-1)/6) := by
  have ha' : a=6*(a/6)+1:=by omega
  have hb' : b=6*(b/6)+1:=by omega
  have hab : a*b=6*(a/6+b/6+6*(a/6 *(b/6)))+1 := by
    grind
  rw [show (a*b-1)/6=a/6+b/6+6*(a/6 *(b/6)) by omega,show (a-1)/6=a/6 by omega,show (b-1)/6=b/6 by omega,pow_add,pow_add,pow_mul,unit_pow_six,one_pow,mul_one]

private lemma multiset_unit_norm (s : Multiset (Ideal ActualEisensteinCubic.O))
    (hs : ∀P∈s,P.IsMaximal ∧ lambda∉P ∧ ringChar (ActualEisensteinCubic.O⧸P)≠2) :
    (s.map (localRowValue u.val)).prod =
      eisEmbedding (u.val^(((s.map Ideal.absNorm).prod-1)/6)) ∧
      (s.map Ideal.absNorm).prod%6=1 := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons P s ih =>
    have hp:=hs P (Multiset.mem_cons_self _ _)
    let : P.IsMaximal:=hp.1
    obtain ⟨hv,hn⟩:=ih (by grind)
    have hP:=show Ideal.absNorm P%6=1 by
        let : Field (ActualEisensteinCubic.O⧸P):=Ideal.Quotient.field P
        let : Fintype (ActualEisensteinCubic.O⧸P):=Fintype.ofFinite _
        obtain ⟨χ,hχ⟩ : ∃χ : MulChar (ActualEisensteinCubic.O⧸P) ActualEisensteinCubic.O,orderOf χ=6 := ⟨_,sexticChar_order P hp.2.1 hp.2.2⟩
        have hdiv:=χ.orderOf_dvd_card_sub_one
        rw [hχ] at hdiv
        have hcard : 1<Fintype.card (ActualEisensteinCubic.O⧸P):=Fintype.one_lt_card
        have hn : Ideal.absNorm P=Fintype.card (ActualEisensteinCubic.O⧸P) := by
          rw [Ideal.absNorm_apply,Submodule.cardQuot_apply,Nat.card_eq_fintype_card]
        omega
    simp only [Multiset.map_cons,Multiset.prod_cons]
    refine ⟨?_,by rw [Nat.mul_mod,hP,hn]⟩
    rw [localRowValue_good _ P hp.2.1,actualSextic_unit_euler P hp.2.1 hp.2.2,hv, show Nat.card (ActualEisensteinCubic.O⧸P)=Ideal.absNorm P by rw [Ideal.absNorm_apply,Submodule.cardQuot_apply],unit_sixth_exponent_mul u _ _ hP hn,map_mul]

theorem idealRowHom_unit_norm (I) (hI : I≠0)
    (hgood : ∀P∈normalizedFactors I,P.IsMaximal ∧ lambda∉P ∧ ringChar (ActualEisensteinCubic.O⧸P)≠2) :
    idealRowHom u.val I=eisEmbedding (u.val^((Ideal.absNorm I-1)/6)) := by
  have hn (s : Multiset (Ideal ActualEisensteinCubic.O)) : (s.map Ideal.absNorm).prod=Ideal.absNorm s.prod := by
    induction s using Multiset.induction_on with
    | empty => simp
    | @cons P s ih => simp only [Multiset.map_cons,Multiset.prod_cons,map_mul,ih]
  have hh:=(multiset_unit_norm u _ hgood).1
  rw [hn,Ideal.prod_normalizedFactors_eq_self hI] at hh
  change (if I=0 then 0 else _) = _
  grind

end

lemma ideal_norm_mod_six_of_good (I) (hI : I≠0)
    (hgood : ∀P∈normalizedFactors I,P.IsMaximal ∧ lambda∉P ∧ ringChar (ActualEisensteinCubic.O⧸P)≠2) :
    Ideal.absNorm I%6=1 := by
  have hn (s : Multiset (Ideal ActualEisensteinCubic.O)) : (s.map Ideal.absNorm).prod=Ideal.absNorm s.prod := by
    induction s using Multiset.induction_on with
    | empty => simp
    | @cons P s ih => simp only [Multiset.map_cons,Multiset.prod_cons,map_mul,ih]
  have hh:=(multiset_unit_norm 1 _ hgood).2
  rwa [hn,Ideal.prod_normalizedFactors_eq_self hI] at hh

theorem idealRowHom_unit_eq_of_norm_mod_thirty_six (u : ActualEisensteinCubic.Oˣ) (I J)
    (hI : I≠0) (hJ : J≠0)
    (hgI : ∀P∈normalizedFactors I,P.IsMaximal ∧ lambda∉P ∧ ringChar (ActualEisensteinCubic.O⧸P)≠2)
    (hgJ : ∀P∈normalizedFactors J,P.IsMaximal ∧ lambda∉P ∧ ringChar (ActualEisensteinCubic.O⧸P)≠2)
    (hmod : Ideal.absNorm I%36=Ideal.absNorm J%36) :
    idealRowHom u.val I=idealRowHom u.val J := by
  rw [idealRowHom_unit_norm u I hI hgI,idealRowHom_unit_norm u J hJ hgJ]
  have hmi:=ideal_norm_mod_six_of_good I hI hgI
  have hmj:=ideal_norm_mod_six_of_good J hJ hgJ
  exact congrArg eisEmbedding (pow_eq_pow_of_modEq (by
      dsimp [Nat.ModEq]
      omega) (unit_pow_six u))

end CanonicalUnitEuler

open scoped MatrixGroups

namespace CubicEisenstein

lemma rowCoordinates_zero : rowCoordinates (0 : Fin 2 → ActualEisensteinCubic.O)=0 := by
  apply norm_le_zero_iff.mp
  have h := coordinates_norm_bound 0
  rwa [show (fun i : Fin 2 => eisEmbedding ((0 : Fin 2 → ActualEisensteinCubic.O) i))=0 by
      funext i
      exact map_zero _,norm_zero,mul_zero] at h

lemma height_times_coordinate_bound (A c v N : ℝ)
    (_hA : 0≤A) (hc : 1≤c) (hv : 1/2≤v) (hN : N≤2*(A+c)) :
    N*v≤5*(A^2+c^2*v^2) := by
  have hcv : v≤c*v := by nlinarith
  have hv2 : v^2≤(c*v)^2 := by nlinarith
  have hcross : 2*v*A≤A^2+c^2*v^2 := by nlinarith [sq_nonneg (A-v)]
  nlinarith

lemma positive_rpow_of_product_bound (h N C σ : ℝ)
    (hh : 0≤h) (hN : 0<N) (hC : 0≤C) (hσ : 0≤σ) (hb : h*N≤C) :
    h^σ≤C^σ*N^(-σ) := by
  have hdiv : h≤C/N := (le_div_iff₀ hN).mpr hb
  have hr := Real.rpow_le_rpow hh hdiv hσ
  rw [Real.div_rpow hC hN.le,div_eq_mul_inv] at hr
  simpa only [Real.rpow_neg hN.le] using hr

section
variable (a b : ℝ) (s : ℂ) (v : ℝ)

def cuspRemainderProfile  :=
  positiveHeightPower s v-cuspSeedProfile a b s v

lemma cuspRemainderProfile_norm_le (hv : 0<v) :
    ‖cuspRemainderProfile a b s v‖≤v^s.re := by
  have hle : 1-cuspTransition a b v≤1 := by
    have := Real.smoothTransition.nonneg ((v-a)/(b-a))
    change 0≤cuspTransition a b v at this
    linarith
  rw [show cuspRemainderProfile a b s v= (1-cuspTransition a b v:ℝ)*positiveHeightPower s v by
      simp only [cuspRemainderProfile,cuspSeedProfile,Complex.ofReal_sub,Complex.ofReal_one]
      ring,norm_mul,Complex.norm_of_nonneg (show 0≤1-cuspTransition a b v from sub_nonneg.mpr (Real.smoothTransition.le_one _)),positiveHeightPower_eq_cpow s v hv,
    Complex.norm_cpow_eq_rpow_re_of_pos hv]
  exact mul_le_of_le_one_left (Real.rpow_nonneg hv.le _) hle

lemma cuspRemainderProfile_zero
    (hab : a<b) (hv : 0<v) (hbv : b≤v) : cuspRemainderProfile a b s v=0 := by
  rw [cuspRemainderProfile, show cuspSeedProfile a b s v=(v:ℂ)^s by simp [cuspSeedProfile,cuspTransition_one a b v hab hbv,positiveHeightPower_eq_cpow s v hv],
    positiveHeightPower_eq_cpow s v hv,sub_self]

end

section
variable (M : SL(2,ActualEisensteinCubic.O))

def translatedCuspRow (r : CuspCosets) : Fin 2 → ActualEisensteinCubic.O :=
  Matrix.vecMul (cosetRow r) M

lemma translatedCuspRow_injective : Function.Injective (translatedCuspRow M) := by
  intro r t h
  apply cosetRow_injective
  simpa only [translatedCuspRow,Matrix.vecMul_vecMul,←Matrix.SpecialLinearGroup.coe_mul,
    mul_inv_cancel,Matrix.SpecialLinearGroup.coe_one,Matrix.vecMul_one] using congrArg (fun u : Fin 2 → ActualEisensteinCubic.O => Matrix.vecMul u
          ((M⁻¹ : SL(2,ActualEisensteinCubic.O)) : Matrix (Fin 2) (Fin 2) ActualEisensteinCubic.O)) h

lemma integral_bottom_coprime : IsCoprime (M 1 0) (M 1 1) := by
  have hd : M 0 0*M 1 1-M 0 1*M 1 0=1 := by
    simpa only [Matrix.det_fin_two] using M.property
  refine ⟨-M 0 1,M 0 0,?_⟩
  linear_combination hd

lemma cosetHeight_integral_chart (r)
    (z) (v) (hv : 0<v) :
    cosetHeight r (integralComplexMatrix M • upperPoint z v hv)=
      transformedHeight z v (eisEmbedding ∘ translatedCuspRow M r) := by
  induction r using Quotient.inductionOn with
  | _ N =>
    change cosetHeight (cosetOf N) (integralComplexMatrix M • upperPoint z v hv)=
      transformedHeight z v (eisEmbedding ∘ translatedCuspRow M (cosetOf N))
    rw [cosetHeight_cosetOf,←integralComplexMatrix_levelThree,
      ←mul_smul,←map_mul,hyperbolicHeight_action_upperPoint]
    simp only [integralComplexMatrix_apply,transformedHeight,heightDenominator,
      Function.comp_apply,translatedCuspRow,cosetRow_cosetOf,row,
      Matrix.SpecialLinearGroup.coe_mul,Matrix.mul_apply,Matrix.vecMul,dotProduct]

end

section
variable (a b : ℝ)

lemma translated_remainder_majorant (s)
    (hab : a<b) (hb : 0≤b) (hs : 0≤s.re)
    (M : SL(2,ActualEisensteinCubic.O)) (z) (hz : ‖z‖≤1) (v) (hv : 1/2≤v)
    (hv0 : 0<v) (r) :
    ‖(cosetCharacter r)⁻¹*cuspRemainderProfile a b s
      (cosetHeight r (integralComplexMatrix M • upperPoint z v hv0))‖≤
      max 5 (2*b) ^s.re*‖rowCoordinates (translatedCuspRow M r)‖^(-s.re) := by
  rw [norm_mul,norm_inv,norm_cosetCharacter,inv_one,one_mul,cosetHeight_integral_chart]
  have hcop := (show IsCoprime (translatedCuspRow M r 0) (translatedCuspRow M r 1) by
      induction r using Quotient.inductionOn with
      | _ N =>
        change IsCoprime (translatedCuspRow M (cosetOf N) 0) (translatedCuspRow M (cosetOf N) 1)
        simpa only [translatedCuspRow,cosetRow_cosetOf,row,Matrix.SpecialLinearGroup.coe_mul,
          Matrix.mul_apply,Matrix.vecMul,dotProduct] using integral_bottom_coprime (N*M))
  have hu := show OAI.CubicEisenstein.translatedCuspRow M r ≠0 by
      intro hz
      exact zero_ne_one (by simpa only [hz,Pi.zero_apply,isCoprime_zero_left,isUnit_zero_iff] using hcop)
  have hN := show 0<‖rowCoordinates (OAI.CubicEisenstein.translatedCuspRow M r)‖ by
      apply norm_pos_iff.mpr
      intro h
      exact hu (rowCoordinates_injective (h.trans rowCoordinates_zero.symm))
  have hv0 : 0<v := by linarith
  have hh := div_pos hv0 (heightDenominator_pos z v hv0 _ (by
      intro h
      apply hu
      funext i
      apply eisEmbedding_injective
      simpa  using congrFun h i))
  have hC : 0≤max 5 (2*b) := by positivity
  by_cases hc : (OAI.CubicEisenstein.translatedCuspRow M r) 0=0
  · obtain ⟨d,hd⟩ := by simpa only [hc,isCoprime_zero_left] using hcop
    have hn : ‖rowCoordinates (OAI.CubicEisenstein.translatedCuspRow M r)‖≤2 := by
      apply (coordinates_norm_bound (OAI.CubicEisenstein.translatedCuspRow M r)).trans
      have hm : ‖fun i => eisEmbedding ((OAI.CubicEisenstein.translatedCuspRow M r) i)‖≤1 := by
        apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
        intro i
        fin_cases i
        · change ‖eisEmbedding ((OAI.CubicEisenstein.translatedCuspRow M r) 0)‖≤1
          simp only [hc,map_zero,norm_zero,zero_le_one]
        · exact (show ‖eisEmbedding ((OAI.CubicEisenstein.translatedCuspRow M r) 1)‖=1 by
            rw [←hd]
            exact GaussGeneratorTransport.norm_eisEmbedding_unit d).le
      nlinarith
    apply (show ‖cuspRemainderProfile a b s (v / OAI.CubicEisenstein.heightDenominator z v (⇑OAI.ConcreteTraceCRT.eisEmbedding ∘ OAI.CubicEisenstein.translatedCuspRow M r))‖≤b^s.re by
        by_cases h : b≤ v / OAI.CubicEisenstein.heightDenominator z v (⇑OAI.ConcreteTraceCRT.eisEmbedding ∘ OAI.CubicEisenstein.translatedCuspRow M r)
        · rw [cuspRemainderProfile_zero a b s (v / OAI.CubicEisenstein.heightDenominator z v (⇑OAI.ConcreteTraceCRT.eisEmbedding ∘ OAI.CubicEisenstein.translatedCuspRow M r)) hab hh h,norm_zero]
          positivity
        · exact (cuspRemainderProfile_norm_le a b s (v / OAI.CubicEisenstein.heightDenominator z v (⇑OAI.ConcreteTraceCRT.eisEmbedding ∘ OAI.CubicEisenstein.translatedCuspRow M r)) hh).trans
            (Real.rpow_le_rpow hh.le (le_of_not_ge h) hs)).trans
    exact positive_rpow_of_product_bound b _ _ _ hb hN hC hs
      (by nlinarith [le_max_right 5 (2*b)])
  · apply (cuspRemainderProfile_norm_le a b s _ hh).trans
    apply positive_rpow_of_product_bound _ _ _ _ hh.le hN hC hs
    exact (show v/(‖eisEmbedding ((OAI.CubicEisenstein.translatedCuspRow M r) 0)*z+eisEmbedding ((OAI.CubicEisenstein.translatedCuspRow M r) 1)‖^2+ ‖eisEmbedding ((OAI.CubicEisenstein.translatedCuspRow M r) 0)‖^2*v^2) *‖rowCoordinates (OAI.CubicEisenstein.translatedCuspRow M r)‖≤5 by
        have hc : 1≤‖eisEmbedding ((OAI.CubicEisenstein.translatedCuspRow M r) 0)‖ := by
          have hh := one_le_normSq_embedding ((OAI.CubicEisenstein.translatedCuspRow M r) 0) hc
          rw [Complex.normSq_eq_norm_sq] at hh
          nlinarith [norm_nonneg (eisEmbedding ((OAI.CubicEisenstein.translatedCuspRow M r) 0))]
        have hden : 0<‖eisEmbedding ((OAI.CubicEisenstein.translatedCuspRow M r) 0)*z+eisEmbedding ((OAI.CubicEisenstein.translatedCuspRow M r) 1)‖^2+
            ‖eisEmbedding ((OAI.CubicEisenstein.translatedCuspRow M r) 0)‖^2*v^2 := by positivity
        rw [div_mul_eq_mul_div]
        apply (div_le_iff₀ hden).mpr
        simpa only [mul_comm v] using
          height_times_coordinate_bound _ _ _ _ (norm_nonneg _) hc hv
            (by
                apply (coordinates_norm_bound (OAI.CubicEisenstein.translatedCuspRow M r)).trans
                apply mul_le_mul_of_nonneg_left _ (by norm_num)
                apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
                intro i
                fin_cases i
                · simp
                · have h : ‖eisEmbedding ((OAI.CubicEisenstein.translatedCuspRow M r) 1)‖≤
                      ‖eisEmbedding ((OAI.CubicEisenstein.translatedCuspRow M r) 0)*z+eisEmbedding ((OAI.CubicEisenstein.translatedCuspRow M r) 1)‖+‖eisEmbedding ((OAI.CubicEisenstein.translatedCuspRow M r) 0)*z‖ := by
                    simpa only [add_sub_cancel_left] using
                      norm_sub_le (eisEmbedding ((OAI.CubicEisenstein.translatedCuspRow M r) 0)*z+eisEmbedding ((OAI.CubicEisenstein.translatedCuspRow M r) 1)) (eisEmbedding ((OAI.CubicEisenstein.translatedCuspRow M r) 0)*z)
                  rw [norm_mul] at h
                  have hm := mul_le_mul_of_nonneg_left hz (norm_nonneg (eisEmbedding ((OAI.CubicEisenstein.translatedCuspRow M r) 0)))
                  grind)).trans (le_max_left _ _)

section
variable (ha : 1≤a) (hab : a<b) (s : ℂ)
include ha hab

lemma cuspCutoffTerm_eq_seedProfile (r) (w) :
    cuspCutoffTerm 1 (cuspSeedProfile a b s) r w=
      (cosetCharacter r)⁻¹*cuspSeedProfile a b s (cosetHeight r w) := by
  unfold cuspCutoffTerm
  split_ifs with h
  · rfl
  · rw [cuspSeedProfile_zero a b s _ hab ((le_of_not_gt h).trans ha),mul_zero]

theorem eisenstein_sub_seed_eq_series (hs : 2<s.re) (w) :
    hyperbolicEisenstein s w-smoothCuspSeed a b s w=
      ∑'r : CuspCosets,(cosetCharacter r)⁻¹*
        cuspRemainderProfile a b s (cosetHeight r w) := by
  rw [hyperbolicEisenstein_eq_height_series,show smoothCuspSeed a b s w=∑'r : CuspCosets, (cosetCharacter r)⁻¹*cuspSeedProfile a b s (cosetHeight r w) by
      unfold smoothCuspSeed cuspCutoffCorrection
      exact tsum_congr (fun r => cuspCutoffTerm_eq_seedProfile a b ha hab s r w),←((show Summable (fun x : CuspCosets => ‖(cosetCharacter x)⁻¹ * (cosetHeight x w : ℂ) ^ s‖) by
          induction w using Quotient.inductionOn with | _ g =>
            apply (summable_norm_summand g s hs).congr
            intro x
            congr 1
            change (cosetCharacter x)⁻¹ *
              rowEnergy (rowOperator g (embeddedRow x)) ^ (-s) =
              (cosetCharacter x)⁻¹ * (rowEnergy (rowOperator g (embeddedRow x)))⁻¹ ^ s
            rw [Complex.ofReal_inv, Complex.inv_cpow_ofReal_nonneg (rowEnergy_nonneg _),
              Complex.cpow_neg]).of_norm).tsum_sub ((cuspCutoffTerm_summable 1 le_rfl _ w).congr
          (fun r => cuspCutoffTerm_eq_seedProfile a b ha hab s r w))]
  apply tsum_congr
  intro r
  rw [cuspRemainderProfile,positiveHeightPower_eq_cpow s _ (by
      induction r using Quotient.inductionOn with
      | _ M => exact (cosetHeight_cosetOf M w).symm ▸ hyperbolicHeight_pos _)]
  ring

end

end

section
variable (b : ℝ) (s : ℂ)

def eisensteinRemainderBound  :=
  max 5 (2*b) ^s.re * ∑'n : Fin 2×Fin 2 →ℤ,‖n‖^(-s.re)

lemma eisensteinRemainderBound_nonneg :
    0≤eisensteinRemainderBound b s :=
  mul_nonneg (Real.rpow_nonneg ((by norm_num : (0:ℝ)≤5).trans (le_max_left _ _)) _)
    (tsum_nonneg (fun n => Real.rpow_nonneg (norm_nonneg n) _))

end

theorem eisenstein_sub_seed_bounded (a b) (ha : 1≤a) (hab : a<b)
    (s) (hs : 4<s.re) (w) :
    ‖hyperbolicEisenstein s w-smoothCuspSeed a b s w‖≤eisensteinRemainderBound b s := by
  obtain ⟨M,z,v,hv,hMw,hz,hfloor⟩ := bianchi_reduction_height_floor w
  rw [show w=integralComplexMatrix M⁻¹ • upperPoint z v hv by rw [←hMw,map_inv,inv_smul_smul]]
  let G : (Fin 2×Fin 2 →ℤ)→ℝ := fun n => max 5 (2*b) ^s.re*‖n‖^(-s.re)
  let f : CuspCosets→ Fin 2×Fin 2 →ℤ := fun r => rowCoordinates (translatedCuspRow M⁻¹ r)
  let R : CuspCosets→ℂ := fun r => (cosetCharacter r)⁻¹*cuspRemainderProfile a b s
    (cosetHeight r (integralComplexMatrix M⁻¹ • upperPoint z v hv))
  have hg : Summable G := (summable_integer_four_rpow s.re hs).mul_left _
  have hi : Function.Injective f := rowCoordinates_injective.comp (translatedCuspRow_injective M⁻¹)
  have hb := translated_remainder_majorant a b s hab (by linarith) (by linarith) M⁻¹ z (by
        rw [Complex.normSq_eq_norm_sq] at hz
        nlinarith) v (show 1/2≤v by
        have hh := Real.sq_sqrt (by norm_num : (0:ℝ)≤2/3)
        have hh0 := Real.sqrt_nonneg (2/3)
        nlinarith) hv
  have hr : Summable (fun r => ‖R r‖) :=
    (hg.comp_injective hi).of_nonneg_of_le (fun _ => norm_nonneg _) hb
  rw [eisenstein_sub_seed_eq_series a b ha hab s (by linarith)]
  apply (norm_tsum_le_tsum_norm hr).trans
  have hsum : ∑'r,‖R r‖ ≤∑'n,G n :=
    Summable.tsum_le_tsum_of_inj f hi (fun _ _ => by positivity) hb hr hg
  simpa only [G,tsum_mul_left,eisensteinRemainderBound] using hsum

theorem kernel_eisenstein_sub_seed_memLp (a b : ℝ) (ha : 1≤a) (hab : a<b)
    (s : ℂ) (hs : 4<s.re) :
    MemLp (fun q => kernelQuotientEisenstein s (by linarith) q-
      kernelQuotientSeed a b s q) 2 (integralQuotientVolume globalKubotaKernel) := by
  apply MemLp.of_bound (measurable_from_quotient.mpr (show Measurable (fun w => hyperbolicEisenstein s w-smoothCuspSeed a b s w) by
      simp_rw [eisenstein_sub_seed_eq_series a b ha hab s (by linarith)]
      apply Measurable.tsum
      intro r
      exact measurable_const.mul ((show Measurable (cuspRemainderProfile a b s) by
          unfold cuspRemainderProfile cuspSeedProfile positiveHeightPower logRatioPower cuspTransition
          fun_prop).comp
        (cosetHeight_continuous r).measurable))).aestronglyMeasurable (eisensteinRemainderBound b s)
  apply Filter.Eventually.of_forall
  intro q
  induction q using Quotient.inductionOn with
  | _ w => exact eisenstein_sub_seed_bounded a b ha hab s hs w
