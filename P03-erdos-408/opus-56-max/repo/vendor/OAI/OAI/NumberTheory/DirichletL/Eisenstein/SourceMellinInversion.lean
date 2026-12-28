module

public import OAI.NumberTheory.DirichletL.Eisenstein.SquarefreeCoefficients

@[expose] public noncomputable section

namespace OAI

open MulChar AddChar Filter Asymptotics MeasureTheory Real Finset Complex ShortDraftLatticeCount ConcreteTraceCRT Ideal NumberField RingOfIntegers Set

open scoped FourierTransform SchwartzMap Classical ContDiff

namespace CubicEisenstein

lemma source_period_of_three_supported
    (hs:∀h,¬ 3 ∣h→sourceResidualFourierCoefficient h=0)
    (a:Eis) (z) (v) (hv:0<v) :
    cubicSourceResidualFunction (upperPoint (z+eisEmbedding a) v hv)=
      cubicSourceResidualFunction (upperPoint z v hv) := by
  rw [cubicSourceResidualFunction_bessel,cubicSourceResidualFunction_bessel]
  apply congrArg (fun t=> 3*Real.pi *constantArithmeticResidue*v^(2/3)+t)
  apply tsum_congr
  intro h
  by_cases hd:3∣h
  · obtain ⟨b,rfl⟩:=hd
    rw [mul_add,AddChar.map_add_eq_mul,show ShortDraftTrace.breveE (cuspFrequency (3*b)*eisEmbedding a)=1 by
        rw [show cuspFrequency (3*b)*eisEmbedding a=cuspFrequency b*(3*eisEmbedding a) by
            unfold cuspFrequency
            rw [map_mul,map_ofNat]
            ring,cuspFrequency_period],mul_one]
  grind

theorem exists_source_coefficient_not_three :
    ∃h,¬ 3 ∣h ∧ sourceResidualFourierCoefficient h≠0 := by
  by_contra hn
  apply cubicSource_not_eisenstein_periodic
  intro a w
  obtain ⟨z,v,hv,rfl⟩:=upperPoint_surjective w
  rw [complexTranslation_action]
  exact source_period_of_three_supported (by grind) a z v hv

end CubicEisenstein

namespace CompletedGauss

section
variable (V : ℝ→ℂ) (a b : ℝ) (ha : 0<a) (hsupp : Function.support V⊆Set.Icc a b) (hV : ContDiff ℝ ∞ V) (σ : ℝ)
include a b ha hsupp hV

lemma compactMellin_vertical_integrable :
    Complex.VerticalIntegrable (mellin V) σ := by
  have hc : HasCompactSupport (CubicReflectionKernel.mellinLogFamily V σ) :=
    HasCompactSupport.of_support_subset_isCompact isCompact_Icc
      (CubicReflectionKernel.mellinLogFamily_support V a b ha hsupp σ)
  have hd : ContDiff ℝ ∞ (CubicReflectionKernel.mellinLogFamily V σ) :=
    (CubicReflectionKernel.mellinLogFamily_smooth V hV).comp (contDiff_const.prodMk contDiff_id)
  let f : 𝓢(ℝ,ℂ) := hc.toSchwartzMap hd
  have hf : Integrable (fun t : ℝ=>(𝓕 f) (t/(2*Real.pi))) := by
    simpa  using
      (𝓕 f).integrable.comp_mul_right' (inv_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero))
  change Integrable (fun t : ℝ=>mellin V (σ+t*Complex.I))
  simpa only [CubicReflectionKernel.mellin_eq_logFamily_fourier,
    SchwartzMap.fourier_coe,show f=CubicReflectionKernel.mellinLogFamily V σ from rfl] using hf

theorem compactMellin_inversion (x) (hx : 0<x) :
    V x= 1/(2*Real.pi) *∫t : ℝ,
      x ^(-(σ +t*Complex.I))*mellin V (σ +t*Complex.I) := by
  have hm := mellinInv_mellin_eq σ V hx
    (CubicReflectionKernel.compact_source_mellin_convergent V a b ha hsupp hV σ)
    (compactMellin_vertical_integrable V a b ha hsupp hV σ) hV.continuous.continuousAt
  simpa only [mellinInv,smul_eq_mul,Complex.real_smul,Complex.ofReal_div,
    Complex.ofReal_one,Complex.ofReal_mul,Complex.ofReal_ofNat] using hm.symm

end

section
variable (r σ t : ℝ) (hr : 0<r)
include hr

lemma positive_cpow_vertical_norm :
    ‖(r:ℂ)^(σ +t*Complex.I)‖=r^σ := by
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hr]
  simp

lemma positive_cpow_negative_vertical_norm :
    ‖(r:ℂ)^(-(σ +t*Complex.I))‖=r^(-σ) := by
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hr]
  simp

end

section
variable (r σ : ℝ) (hr : 0<r)
include hr

lemma positive_cpow_vertical_continuous :
    Continuous (fun t : ℝ=>(r:ℂ)^(σ +t*Complex.I)) := by
  let : NeZero (r:ℂ) := ⟨Complex.ofReal_ne_zero.mpr hr.ne'⟩
  fun_prop

lemma positive_cpow_negative_vertical_continuous :
    Continuous (fun t : ℝ=>(r:ℂ)^(-(σ +t*Complex.I))) := by
  let : NeZero (r:ℂ) := ⟨Complex.ofReal_ne_zero.mpr hr.ne'⟩
  fun_prop

end

section
variable (M : ℝ→ℂ)

section
variable (hM : Integrable M) (r σ : ℝ) (hr : 0<r)
include hM hr

lemma vertical_power_mul_integrable :
    Integrable (fun t : ℝ=> r ^(σ +t*Complex.I)*M t) := by
  apply (hM.norm.const_mul (r^σ)).mono'
    ((positive_cpow_vertical_continuous r σ hr).aestronglyMeasurable.mul hM.aestronglyMeasurable)
  exact Filter.Eventually.of_forall (fun t=>by simp only [Pi.mul_apply,norm_mul,positive_cpow_vertical_norm r σ t hr,le_refl])

lemma weighted_vertical_power_integrable (c) :
    Integrable (fun t : ℝ=>c* r ^(-(σ +t*Complex.I))*M t) := by
  apply (hM.norm.const_mul (‖c‖*r^(-σ))).mono'
    ((continuous_const.mul (positive_cpow_negative_vertical_continuous r σ hr)).aestronglyMeasurable.mul hM.aestronglyMeasurable)
  exact Filter.Eventually.of_forall (fun t=>by
    simp only [Pi.mul_apply,norm_mul,positive_cpow_negative_vertical_norm r σ t hr,le_refl])

end

lemma weighted_vertical_power_integral_norm (r σ : ℝ) (hr : 0<r) (c) :
    ∫t : ℝ,‖c* r ^(-(σ +t*Complex.I))*M t‖ =
      ‖c‖*r^(-σ) * ∫t : ℝ,‖M t‖ := by
  simp only [norm_mul,positive_cpow_negative_vertical_norm r σ _ hr,integral_const_mul]

end

theorem weighted_vertical_sum_integral {α } [Countable α]
    (r : α→ℝ) (hr : ∀i,0<r i) (c : α→ℂ) (σ : ℝ)
    (hc : Summable (fun i=>‖c i‖* r i ^(-σ)))
    (M) (hM : Integrable M) :
    ∑' i,∫t : ℝ,c i* r i ^(-(σ +t*Complex.I))*M t =
      ∫t : ℝ,(∑' i,c i* r i ^(-(σ +t*Complex.I)))*M t := by
  have hi (i : α) := weighted_vertical_power_integrable M hM (r i) σ (hr i) (c i)
  rw [integral_tsum_of_summable_integral_norm hi (by
      simp only [weighted_vertical_power_integral_norm M _ σ (hr _) _]
      exact hc.mul_right _)]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun t=>tsum_mul_right)

lemma positive_quotient_cpow_neg (r X : ℝ) (hr : 0<r) (hX : 0<X) (s : ℂ) :
    ((r/X:ℝ):ℂ)^(-s)=(r:ℂ)^(-s)*(X:ℂ)^s := by
  rw [Complex.ofReal_div,Complex.div_cpow_ofReal_nonneg hr.le hX.le,
    Complex.cpow_neg,Complex.cpow_neg,div_inv_eq_mul]

theorem weightedMellin_inversion {α } [Countable α]
    (r : α→ℝ) (hr : ∀i,0<r i) (c : α→ℂ) (σ : ℝ)
    (hc : Summable (fun i=>‖c i‖* r i ^(-σ)))
    (V) (a b) (ha : 0<a)
    (hsupp : Function.support V⊆Set.Icc a b) (hV : ContDiff ℝ ∞ V)
    (X) (hX : 0<X) :
    ∑'i,c i*V (r i/X) = 1/(2*Real.pi) *∫t : ℝ,
      mellin V (σ +t*Complex.I)* X ^(σ +t*Complex.I)*
        ∑'i,c i* r i ^(-(σ +t*Complex.I)) := by
  let M : ℝ→ℂ := fun t=>(X:ℂ)^((σ:ℂ)+t*Complex.I)*mellin V ((σ:ℂ)+t*Complex.I)
  have hi (i : α) : c i*V (r i/X)=(1/(2*Real.pi):ℂ)*
      ∫t : ℝ,c i*(r i:ℂ)^(-((σ:ℂ)+t*Complex.I))*M t := by
    rw [compactMellin_inversion V a b ha hsupp hV σ _ (div_pos (hr i) hX), ←mul_assoc,mul_comm (c i),mul_assoc,←integral_const_mul]
    grind [positive_quotient_cpow_neg]
  simp_rw [hi]
  rw [tsum_mul_left,weighted_vertical_sum_integral r hr c σ hc M (vertical_power_mul_integrable _
        (compactMellin_vertical_integrable V a b ha hsupp hV σ) X σ hX)]
  grind

lemma angularFactor_norm_le_one (a : ActualEisensteinCubic.O) : ‖FiniteGaussPhase.angularFactor a‖≤1 := by
  by_cases ha : a=0
  · subst a; simp [FiniteGaussPhase.angularFactor]
  · exact (FiniteGaussPhase.norm_angularFactor a ha).le

section
variable (I : Ideal ActualEisensteinCubic.O) (hI : primaryGenerator I≠0)

lemma cubicRow_norm_le_one (x : ActualEisensteinCubic.O⧸I) :
    ‖cubicRow I hI x‖≤1 := by
  unfold cubicRow
  rw [norm_prod]
  apply Finset.prod_le_one₀
  · grind
  · intro i hi
    exact FiniteRayExpansion.norm_char_le_one _ _

lemma gaussTwo_norm_le_sqrt :
    ‖gaussTwo I hI‖≤Real.sqrt (Ideal.absNorm I) := by
  let n := primaryGenerator I
  let : Finite (ActualEisensteinCubic.O⧸Ideal.span {n}) := finite_quotient_span hI
  let : Fintype (ActualEisensteinCubic.O⧸Ideal.span {n}) := Fintype.ofFinite _
  let e := Ideal.quotEquivOfEq (primaryGenerator_spec I hI).1
  let ψ := eisTraceModChar ShortDraftTrace.breveE ConcreteBreveE.breveE_period_coordinates n hI
  have hsum : ‖∑x : ActualEisensteinCubic.O⧸Ideal.span {n},cubicRow I hI (e x)*ψ x‖≤ Ideal.absNorm I := by
    calc
      _≤_ := norm_sum_le _ _
      _≤∑_x : ActualEisensteinCubic.O⧸Ideal.span {n},1 := by
        apply Finset.sum_le_sum
        intro x hx
        rw [norm_mul,AddChar.norm_apply,mul_one]
        exact cubicRow_norm_le_one I hI _
      _= Ideal.absNorm I := by
        simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one]
        congr 1
        rw [←Nat.card_eq_fintype_card,←Submodule.cardQuot_apply,←Ideal.absNorm_apply,
          (primaryGenerator_spec I hI).1]
  change ‖(∑x : ActualEisensteinCubic.O⧸Ideal.span {n},cubicRow I hI (e x)*ψ x)/(‖eisEmbedding n‖)‖≤_
  rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _),primaryGenerator_norm I hI]
  apply (div_le_iff₀ (Real.sqrt_pos.mpr (by exact_mod_cast Nat.pos_of_ne_zero (fun h=>primaryGenerator_ne_zero_ideal I hI (Ideal.absNorm_eq_zero_iff.mp h))))).mpr
  grind

end

section
variable (Ψ : ActualEisensteinCubic.O→*ℂ) (hΨ : ∀a,‖Ψ a‖≤1) (I : Ideal ActualEisensteinCubic.O)
include hΨ

lemma columnWeight_div_sqrt_norm_le_one :
    ‖columnWeight Ψ I/(Real.sqrt (Ideal.absNorm I))‖≤1 := by
  by_cases hI : Squarefree I ∧ primaryGenerator I≠0
  · rw [columnWeight_eq Ψ I hI.1 hI.2,norm_div,norm_mul,norm_mul,norm_star,
      FiniteGaussPhase.norm_angularFactor _ hI.2,one_mul,
      Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)]
    apply (div_le_one (Real.sqrt_pos.mpr (by exact_mod_cast Nat.pos_of_ne_zero (fun h=>primaryGenerator_ne_zero_ideal I hI.2 (Ideal.absNorm_eq_zero_iff.mp h))))).mpr
    exact (mul_le_of_le_one_right (norm_nonneg _) (hΨ _)).trans (gaussTwo_norm_le_sqrt I hI.2)
  · simp only [columnWeight,squarefreeGaussCoefficient,dite_eq_right hI,zero_mul,zero_div,norm_zero,zero_le_one]

lemma cubeWeight_norm_le_one :
    ‖cubeWeight Ψ I‖≤1 := by
  by_cases hI : I=0
  · subst I; simp
  have hN : 1≤(Ideal.absNorm I:ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (fun h=>hI (Ideal.absNorm_eq_zero_iff.mp h))
  have hn : 0<(Ideal.absNorm I:ℝ) := lt_of_lt_of_le zero_lt_one hN
  change ‖star (FiniteGaussPhase.angularFactor (primaryGenerator I))^3*
    Ψ (primaryGenerator I)^3/(Ideal.absNorm I:ℂ)‖≤1
  rw [norm_div,norm_mul,norm_pow,norm_star,norm_pow,Complex.norm_natCast]
  apply (div_le_one hn).mpr
  apply le_trans _ hN
  calc
    _≤_ := mul_le_mul
      (pow_le_one₀ (norm_nonneg _) (angularFactor_norm_le_one _))
      (pow_le_one₀ (norm_nonneg _) (hΨ _)) (pow_nonneg (norm_nonneg _) _) zero_le_one
    _=1 := one_mul _

end

section

open CubicEisenstein

abbrev CompletedMellinIndex := NonzeroIdeal×NonzeroIdeal

def completedMellinLength (p : CompletedMellinIndex)  :=
  Ideal.absNorm p.1.1 *(Ideal.absNorm p.2.1:ℝ)^3

def completedMellinCoefficient (Ψ : ActualEisensteinCubic.O→*ℂ) (p : CompletedMellinIndex)  :=
  columnWeight Ψ p.1.1/ Real.sqrt (Ideal.absNorm p.1.1) *cubeWeight Ψ p.2.1

lemma nonzeroIdeal_norm_pos (I : NonzeroIdeal) : 0<(Ideal.absNorm I.1:ℝ) := by
  exact_mod_cast Nat.pos_of_ne_zero (fun h=>I.2 (Ideal.absNorm_eq_zero_iff.mp h))

lemma completedMellinLength_pos (p) : 0<completedMellinLength p :=
  mul_pos (nonzeroIdeal_norm_pos p.1) (pow_pos (nonzeroIdeal_norm_pos p.2) 3)

lemma completedMellinCoefficient_norm_le_one (Ψ) (hΨ : ∀a,‖Ψ a‖≤1)
    (p) : ‖completedMellinCoefficient Ψ p‖≤1 := by
  rw [completedMellinCoefficient,norm_mul]
  exact (mul_le_mul_of_nonneg_right (columnWeight_div_sqrt_norm_le_one Ψ hΨ p.1.1)
    (norm_nonneg _)).trans (by simpa  using cubeWeight_norm_le_one Ψ hΨ p.2.1)

lemma nonzeroIdeal_norm_rpow_summable (σ : ℝ) (hσ : 1<σ) :
    Summable (fun I : NonzeroIdeal=>(Ideal.absNorm I.1:ℝ)^(-σ)) := by
  apply ((fullIdealWeight_summable_norm σ (by simpa using hσ)).subtype (fun I=>I≠0)).congr
  intro I
  change ‖fullIdealWeight σ I.1‖= Ideal.absNorm I.1 ^(-σ)
  rw [fullIdealWeight,ite_eq_right I.2]
  simpa  using
    Complex.norm_cpow_eq_rpow_re_of_pos (nonzeroIdeal_norm_pos I) (-σ)

lemma completedMellinLength_rpow (p) (σ : ℝ) :
    completedMellinLength p ^(-σ)=
      (Ideal.absNorm p.1.1:ℝ)^(-σ)*(Ideal.absNorm p.2.1:ℝ)^(-(3*σ)) := by
  rw [completedMellinLength,Real.mul_rpow (nonzeroIdeal_norm_pos p.1).le
    (pow_nonneg (nonzeroIdeal_norm_pos p.2).le _),←Real.rpow_natCast_mul (nonzeroIdeal_norm_pos p.2).le]
  simp

variable (Ψ : ActualEisensteinCubic.O→*ℂ)

theorem completedMellinCoefficient_summable (hΨ : ∀a,‖Ψ a‖≤1)
    (σ : ℝ) (hσ : 1<σ) :
    Summable (fun p=>‖completedMellinCoefficient Ψ p‖* completedMellinLength p ^(-σ)) := by
  apply ((nonzeroIdeal_norm_rpow_summable σ hσ).mul_of_nonneg (nonzeroIdeal_norm_rpow_summable (3*σ) (by linarith)) (fun I=>Real.rpow_nonneg (nonzeroIdeal_norm_pos I).le _)
        (fun J=>Real.rpow_nonneg (nonzeroIdeal_norm_pos J).le _)).of_nonneg_of_le
  · intro p; exact mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (completedMellinLength_pos p).le _)
  · intro p
    rw [←completedMellinLength_rpow]
    exact mul_le_of_le_one_left (Real.rpow_nonneg (completedMellinLength_pos p).le _)
      (completedMellinCoefficient_norm_le_one Ψ hΨ p)

def completedDirichletSeries (s : ℂ)  :=
  ∑'p : CompletedMellinIndex,completedMellinCoefficient Ψ p*
    completedMellinLength p ^(1/2-s)

theorem completedT_eq_mellin_index (W)
    (hW : HasCompactSupport W) (X) (hX : 0<X) :
    completedT Ψ W X=∑'p : CompletedMellinIndex,
      completedMellinCoefficient Ψ p*Vstar W (completedMellinLength p/X) := by
  calc
    _=_ := by
      symm
      unfold completedT
      apply tsum_subtype_eq_of_support_subset
        (s:={I:Ideal ActualEisensteinCubic.O|I≠0}) (f:=fun I=>∑'J:Ideal ActualEisensteinCubic.O,summand Ψ W X I J)
      intro I hI hz
      subst I
      exact hI (by simp only [summand_zero_left,tsum_zero])
    _=_ := by
      apply tsum_congr
      intro I
      symm
      apply tsum_subtype_eq_of_support_subset
        (s:={J:Ideal ActualEisensteinCubic.O|J≠0}) (f:=summand Ψ W X I.1)
      intro J hJ hz
      subst J
      exact hJ (summand_zero_right Ψ W X I.1)
    _=_ := ((completedT_summable Ψ W hW X hX).comp_injective (show Function.Injective (fun p : CompletedMellinIndex=>(p.1.1,p.2.1)) by
            intro p q h
            grind)).tsum_prod.symm
    _=_ := rfl

theorem completedT_initial_mellin (hΨ : ∀a,‖Ψ a‖≤1)
    (W) (a b) (ha : 0<a)
    (hsupp : Function.support W⊆Set.Icc a b) (hW : ContDiff ℝ ∞ W)
    (X) (hX : 0<X) :
    completedT Ψ W X= 1/(2*Real.pi) *∫t : ℝ,
      mellin (Vstar W) (3/2 +t*Complex.I)* X ^(3/2 +t*Complex.I)*
        completedDirichletSeries Ψ (2 +t*Complex.I) := by
  let : Countable ActualEisensteinCubic.O := ActualEisensteinCubic.latticeCoordEquiv.injective.countable
  let : Countable (Ideal ActualEisensteinCubic.O) := ConcretePrimeRowBridge.idealGenerator_injective.countable
  have hWc : HasCompactSupport W :=
    HasCompactSupport.of_support_subset_isCompact isCompact_Icc hsupp
  rw [completedT_eq_mellin_index Ψ W hWc X hX]
  have hd (t : ℝ) : completedDirichletSeries Ψ ((2:ℂ)+t*Complex.I)=
      ∑'p : CompletedMellinIndex,completedMellinCoefficient Ψ p*
        (completedMellinLength p:ℂ)^(-((3/2:ℂ)+t*Complex.I)) := by
    unfold completedDirichletSeries
    ring
  simpa only [hd,Complex.ofReal_div,Complex.ofReal_ofNat] using weightedMellin_inversion completedMellinLength completedMellinLength_pos
        (completedMellinCoefficient Ψ) (3/2)
        (completedMellinCoefficient_summable Ψ hΨ (3/2) (by norm_num))
        (Vstar W) a b ha (Vstar_support W a b hsupp) (Vstar_contDiff W a b ha hsupp hW) X hX

end

section
variable {α : Type*} (r : α→ℝ) (hr : ∀i,0<r i) (c : α→ℂ) (σ : ℝ) (hc : Summable (fun i=>‖c i‖*(r i)^(-σ)))
include hr hc

lemma weighted_vertical_series_continuous :
    Continuous (fun t : ℝ=>∑'i,c i* r i ^(-(σ +t*Complex.I))) := by
  apply continuous_tsum
    (fun i=>continuous_const.mul (positive_cpow_negative_vertical_continuous _ σ (hr i))) hc
  intro i t
  change ‖c i* r i ^(-(σ+t*Complex.I))‖≤‖c i‖* r i ^(-σ)
  rw [norm_mul,positive_cpow_negative_vertical_norm _ _ _ (hr i)]

lemma weighted_vertical_series_norm (t : ℝ) :
    ‖∑'i,c i* r i ^(-(σ +t*Complex.I))‖≤∑'i,‖c i‖* r i ^(-σ) := by
  have he (i : α) : ‖c i*(r i:ℂ)^(-((σ:ℂ)+t*Complex.I))‖=‖c i‖* r i ^(-σ) := by
    rw [norm_mul,positive_cpow_negative_vertical_norm _ _ _ (hr i)]
  simpa only [he] using norm_tsum_le_tsum_norm (hc.congr (fun i=>(he i).symm))

end

section
variable (Ψ : ActualEisensteinCubic.O→*ℂ)

lemma completedDirichletSeries_initial (t : ℝ) :
    completedDirichletSeries Ψ (2 +t*Complex.I)=
      ∑'p : CompletedMellinIndex,completedMellinCoefficient Ψ p*
        completedMellinLength p ^(-(3/2 +t*Complex.I)) := by
  unfold completedDirichletSeries
  ring

theorem completedT_initial_mellin_integrable (hΨ : ∀a,‖Ψ a‖≤1)
    (W) (a b) (ha : 0<a)
    (hsupp : Function.support W⊆Set.Icc a b) (hW : ContDiff ℝ ∞ W)
    (X : ℝ) (hX : 0<X) :
    Integrable (fun t : ℝ=>mellin (Vstar W) (3/2 +t*Complex.I)*
      X ^(3/2 +t*Complex.I)*completedDirichletSeries Ψ (2 +t*Complex.I)) := by
  have hsum := completedMellinCoefficient_summable Ψ hΨ (3/2) (by norm_num)
  have hc := weighted_vertical_series_continuous completedMellinLength completedMellinLength_pos
    (completedMellinCoefficient Ψ) (3/2) hsum
  simpa only [Complex.ofReal_div,Complex.ofReal_ofNat,completedDirichletSeries_initial,
    mul_comm (mellin (Vstar W) _)] using (vertical_power_mul_integrable _ (by
            simpa only [Complex.VerticalIntegrable,Complex.ofReal_div,Complex.ofReal_ofNat] using
              compactMellin_vertical_integrable _ a b ha (Vstar_support W a b hsupp)
                (Vstar_contDiff W a b ha hsupp hW) (3/2)) X (3/2) hX).mul_bdd hc.aestronglyMeasurable (Filter.Eventually.of_forall (weighted_vertical_series_norm completedMellinLength completedMellinLength_pos
                      (completedMellinCoefficient Ψ) (3/2) hsum))

end

def dualIdealDyad (j : ℕ) : Finset (Ideal Eis) :=
  (ConcretePrimeRowBridge.idealsUpTo (2^j)).filter
    (fun I => Nat.clog 2 (Ideal.absNorm I)=j)

lemma mem_dualIdealDyad (I) (j) :
    I∈dualIdealDyad j ↔ I≠0 ∧ Nat.clog 2 (Ideal.absNorm I)=j := by
  simp only [dualIdealDyad,Finset.mem_filter,ConcretePrimeRowBridge.mem_idealsUpTo]
  constructor
  · grind
  · rintro ⟨hI,hj⟩
    refine ⟨⟨Nat.one_le_iff_ne_zero.mpr (Ideal.absNorm_eq_zero_iff.not.mpr hI),?_⟩,hj⟩
    simpa only [hj] using Nat.le_pow_clog (by norm_num : 1<2) (Ideal.absNorm I)

lemma dualIdealDyad_bounds (j) (I) (hI : I∈dualIdealDyad j) :
    I≠0 ∧ 2 ^j/2≤(Ideal.absNorm I:ℝ) ∧ Ideal.absNorm I ≤(2:ℝ)^j := by
  obtain ⟨hn,hj⟩:= (mem_dualIdealDyad I j).mp hI
  have hu:=Nat.le_pow_clog (by norm_num : 1<2) (Ideal.absNorm I)
  have hl:=two_pow_clog_le_double (Ideal.absNorm I)
    (Nat.one_le_iff_ne_zero.mpr (Ideal.absNorm_eq_zero_iff.not.mpr hn))
  rw [hj] at hu hl
  refine ⟨hn,?_,by exact_mod_cast hu⟩
  have he : 2^j≤2*(Ideal.absNorm I:ℝ):=by exact_mod_cast hl
  linarith

abbrev NonzeroDualIdeal := {I : Ideal Eis // I≠0}

def dualDyadicIndexEquiv :
    (ℕ×NonzeroDualIdeal×NonzeroDualIdeal) ≃
      (Σ i : ℕ×ℕ×ℕ, (dualIdealDyad i.2.2)×(dualIdealDyad i.2.1)) where
  toFun x := ⟨(x.1,Nat.clog 2 (Ideal.absNorm x.2.2.val),Nat.clog 2 (Ideal.absNorm x.2.1.val)),
    ⟨⟨x.2.1.val,(mem_dualIdealDyad _ _).mpr ⟨x.2.1.property,rfl⟩⟩,
      ⟨x.2.2.val,(mem_dualIdealDyad _ _).mpr ⟨x.2.2.property,rfl⟩⟩⟩⟩
  invFun x := ⟨x.1.1,⟨x.2.1.val,((mem_dualIdealDyad _ _).mp x.2.1.property).1⟩,
    ⟨x.2.2.val,((mem_dualIdealDyad _ _).mp x.2.2.property).1⟩⟩
  left_inv x := by simp
  right_inv x := by
    rcases x with ⟨⟨m,j,k⟩,⟨⟨I,hI⟩,⟨J,hJ⟩⟩⟩
    have hi:=((mem_dualIdealDyad I k).mp hI).2
    have hj:=((mem_dualIdealDyad J j).mp hJ).2
    dsimp only
    subst k
    subst j
    rfl

theorem tsum_dualIdealDyads
    (f : ℕ×NonzeroDualIdeal×NonzeroDualIdeal → ℂ) (hf : Summable f) :
    ∑'x, f x = ∑'i : ℕ×ℕ×ℕ,
      ∑n : dualIdealDyad i.2.2, ∑b : dualIdealDyad i.2.1,
        f (i.1,⟨n.val,((mem_dualIdealDyad _ _).mp n.property).1⟩,
          ⟨b.val,((mem_dualIdealDyad _ _).mp b.property).1⟩) := by
  let g := f ∘ dualDyadicIndexEquiv.symm
  calc
    _ = _ := (dualDyadicIndexEquiv.symm.tsum_eq f).symm
    _ = _ := Summable.tsum_sigma' (fun _=>hasSum_fintype _ |>.summable) (dualDyadicIndexEquiv.symm.summable_iff.mpr hf)
    _ = _ := by
      apply tsum_congr
      intro i
      rw [tsum_fintype,Fintype.sum_prod_type]
      rfl
