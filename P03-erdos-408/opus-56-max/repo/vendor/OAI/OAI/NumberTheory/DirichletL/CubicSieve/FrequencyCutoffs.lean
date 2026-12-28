module

public import OAI.NumberTheory.DirichletL.QuadraticSieve.PrincipalTruncation

@[expose] public noncomputable section

namespace OAI

open MulChar Filter Finset Complex ActualEisensteinCubic EisensteinEmbedding ConcreteTraceCRT Ideal NumberField UniqueFactorizationMonoid Set

open scoped SchwartzMap Classical

namespace SecondPassArithmetic

section

open FirstPassCubeLabels (columnLog primeProductNorm primeProductNorm_pos)

open ConcreteTraceCRT (eisEmbedding)

theorem columnLog_norm_upper {ι : Type*} (p : ι → O) (hp : ∀ i, p i ≠ 0)
    (X M) (hX : 0 < X) (S) (hS : columnLog p X S ≤ M) :
    primeProductNorm p S ≤ X * Real.exp M := by
  have he := Real.exp_le_exp.mpr hS
  rw [columnLog, Real.exp_log (div_pos (primeProductNorm_pos p hp S) hX)] at he
  exact (div_le_iff₀ hX).mp he |>.trans_eq (mul_comm _ _)

section
variable (scale H : ℝ)

def secondFrequencyCutoff : Finset O :=
  ShortDraftLatticeCount.rowNormBall ⌈H/scale⌉₊

theorem mem_secondFrequencyCutoff (k : O)
    (hk : ‖eisEmbedding k‖^2 ≤ H/scale) : k ∈ secondFrequencyCutoff scale H := by
  apply ShortDraftLatticeCount.mem_rowNormBall_of_absNorm_le
  rw [eisEmbedding_norm_sq_eq_absNorm_span] at hk
  exact_mod_cast hk.trans (Nat.le_ceil (H/scale))

end

theorem active_norm_sq_disjoint {ι } [DecidableEq ι] (p : ι → O)
    (S T : Finset ι) (hd : Disjoint S T) :
    ‖eisEmbedding (∏ i : activeSupport T S, p i.val)‖^2 =
      primeProductNorm p S * primeProductNorm p T := by
  rw [Finset.prod_coe_sort]
  simp only [activeSupport, Finset.sdiff_eq_self_of_disjoint hd,
    Finset.sdiff_eq_self_of_disjoint hd.symm, Finset.prod_union hd.symm, map_mul, norm_mul, mul_pow]
  simp only [primeProductNorm]
  ring

end

section

open ConcreteTraceCRT (eisEmbedding)

open EisensteinSchwartzPoisson (paperRadialFourier)

variable {ι : Type*} [DecidableEq ι]
  (p : ι → O) (hp : ∀ i, p i ≠ 0) [∀ i, (Ideal.span {p i}).IsMaximal]
  (hg : ∀ i, lambda ∉ Ideal.span {p i})
  (hinj : Function.Injective (fun i => Ideal.span {p i}))

variable (F : Finset ι) (Ψ : O →* ℂ) (m c d : O) (H : Finset ι → ℂ) (W : 𝓢(ℝ, ℂ)) (Y : ℝ) (K : Finset ι → Finset ι → Finset O)

def truncatedSecondZero  :=
  Y * paperRadialFourier W 0 *
    ∑ G ∈ F.powerset,
      (‖secondInputCoefficient p hg Ψ m c d (fun _ => 1) G‖ ^ 2 : ℝ) * star (H G) * H G *
      ∑ E : G.powerset, if 0 ∈ K G E.val then
        (UniqueFactorizationMonoid.moebius (∏ i ∈ E.val, Ideal.span {p i}) : ℂ) /
          (‖eisEmbedding (primeSubsetGenerator (fun i => Ideal.span {p i}) E.val)‖ ^ 2 : ℝ)
        else 0

theorem truncatedSecondSource_eq_nonzero_add_zero :
    truncatedSecondSource p hp hg hinj F Ψ m c d H W Y K =
      truncatedSecondSource p hp hg hinj F Ψ m c d H W Y (fun G E => (K G E).erase 0) +
        truncatedSecondZero p hg F Ψ m c d H W Y K := by
  unfold truncatedSecondSource truncatedSecondZero
  simp only [Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro G hG
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro E hE
  by_cases h0 : 0 ∈ K G E.val
  · rw [← Finset.sum_erase_add _ _ h0]
    congr 1
    simp only [ite_eq_left h0, secondFrequencyKernel_zero, Finset.union_empty,
      secondSourceCommonCoefficient]
    ring
  · simp only [Finset.erase_eq_of_notMem h0, ite_eq_right h0, mul_zero, add_zero]

end

end SecondPassArithmetic

namespace CubicEisenstein

open CubicJacobiGlobal CompletedGauss

open PrimaryIdealUnitReindex (GoodIdeal)

def ramifiedIdeal : Ideal O := Ideal.span {lambda}

lemma ramifiedIdeal_prime : Prime ramifiedIdeal := Ideal.prime_of_isPrime (Ideal.span_singleton_eq_bot.not.mpr residue_lambda_prime.ne_zero)
    ((Ideal.span_singleton_prime residue_lambda_prime.ne_zero).mpr residue_lambda_prime)

lemma goodIdeal_iff_not_ramified (I : Ideal O) :
    primaryGenerator I ≠ 0 ↔ ¬ ramifiedIdeal ∣ I := by
  rw [← ConcretePrimeRowBridge.span_idealGenerator I,
    PrimaryIdealUnitReindex.primaryGenerator_span_ne_zero_iff,
    Ideal.dvd_iff_le,ramifiedIdeal,Ideal.span_singleton_le_span_singleton]

lemma ramifiedIdeal_absNorm : Ideal.absNorm ramifiedIdeal=3 := absNorm_span_lambda

lemma prime_power_remainder_multiplicity {R } [CommMonoidWithZero R]
    [IsCancelMulZero R] {p a : R} (hp : Prime p) (ha : ¬ p ∣ a) (n : ℕ) :
    multiplicity p (p^n*a)=n := by
  apply multiplicity_eq_of_dvd_of_not_dvd ⟨a,rfl⟩
  intro hd
  rw [pow_succ] at hd
  exact ha ((mul_dvd_mul_iff_left (pow_ne_zero n hp.ne_zero)).mp hd)

abbrev NonzeroIdeal := {I : Ideal O // I ≠ 0}

def lambdaFactorMap (p : ℕ × GoodIdeal) : NonzeroIdeal :=
  ⟨ramifiedIdeal^p.1*p.2.1,mul_ne_zero (pow_ne_zero _ ramifiedIdeal_prime.ne_zero)
    (primaryGenerator_ne_zero_ideal _ p.2.2)⟩

lemma lambdaFactorMap_bijective : Function.Bijective lambdaFactorMap := by
  constructor
  · rintro ⟨n,I⟩ ⟨m,J⟩ heq
    have hh : ramifiedIdeal^n*I.1=ramifiedIdeal^m*J.1 := congrArg Subtype.val heq
    have hn : n=m := by
      have hm := congrArg (multiplicity ramifiedIdeal) hh
      rw [prime_power_remainder_multiplicity ramifiedIdeal_prime
        ((goodIdeal_iff_not_ramified I.1).mp I.2),
        prime_power_remainder_multiplicity ramifiedIdeal_prime
        ((goodIdeal_iff_not_ramified J.1).mp J.2)] at hm
      exact hm
    subst m
    have hIJ : I=J := Subtype.ext (mul_left_cancel₀ (pow_ne_zero n ramifiedIdeal_prime.ne_zero) hh)
    subst J
    rfl
  · intro I
    obtain ⟨J,hJ,hnot⟩ := (FiniteMultiplicity.of_prime_left ramifiedIdeal_prime I.2).exists_eq_pow_mul_and_not_dvd
    refine ⟨(multiplicity ramifiedIdeal I.1,⟨J,(goodIdeal_iff_not_ramified J).mpr hnot⟩), ?_⟩
    exact Subtype.ext hJ.symm

def lambdaFactorEquiv  :=
  Equiv.ofBijective lambdaFactorMap lambdaFactorMap_bijective

lemma ideal_pow_injective {n : ℕ} (hn : n ≠ 0) :
    Function.Injective (fun I : Ideal O => I^n) := by
  intro I J h
  dsimp only at h
  apply le_antisymm
  · apply Ideal.dvd_iff_le.mp
    apply (pow_dvd_pow_iff_dvd hn).mp
    rw [h]
  · apply Ideal.dvd_iff_le.mp
    apply (pow_dvd_pow_iff_dvd hn).mp
    rw [h]

lemma lambdaFactor_generator_span (n : ℕ) (I : GoodIdeal) :
    Ideal.span {lambda^n*primaryGenerator I.1}=ramifiedIdeal^n*I.1 := by
  rw [← Ideal.span_singleton_mul_span_singleton,← Ideal.span_singleton_pow,
    (primaryGenerator_spec I.1 I.2).1]
  rfl

lemma three_dvd_lambda_sq : (3:O) ∣ lambda^2 := by
  have h := three_dvd_primary_sub_one (lambda^2+1) (by simp)
  simpa  using h

def cubeSign : Bool → O
  | false => 1
  | true => -1

section
variable (b : Bool)

lemma cubeSign_isUnit : IsUnit (cubeSign b) := by
  cases b <;> simp [cubeSign]

lemma cubeSign_cube : cubeSign b ^3=cubeSign b := by
  cases b <;> norm_num [cubeSign]

end

lemma cubeSign_injective : Function.Injective cubeSign := by
  intro a b h
  cases a <;> cases b <;> try rfl
  all_goals norm_num [cubeSign] at h

def cubeBase (n : ℕ) (I : GoodIdeal) : O := lambda^(n+1)*primaryGenerator I.1

def cubeColumn (b) (n) (I)  := cubeSign b* cubeBase n I ^3

lemma cubeBase_ne_zero (n) (I) : cubeBase n I ≠ 0 :=
  mul_ne_zero (pow_ne_zero _ residue_lambda_prime.ne_zero) I.2

section
variable (b : Bool) (n : ℕ) (I : GoodIdeal)

lemma cubeColumn_ne_zero : cubeColumn b n I ≠ 0 :=
  mul_ne_zero (cubeSign_isUnit b).ne_zero (pow_ne_zero 3 (cubeBase_ne_zero n I))

lemma cubeColumn_cube :
    cubeColumn b n I=(cubeSign b*cubeBase n I)^3 := by
  rw [mul_pow,cubeSign_cube]
  rfl

lemma cubeColumn_span :
    Ideal.span {cubeColumn b n I}=(ramifiedIdeal^(n+1)*I.1)^3 := by
  rw [cubeColumn,Ideal.span_singleton_mul_left_unit (cubeSign_isUnit b),
    ← Ideal.span_singleton_pow]
  change Ideal.span {lambda^(n+1)*primaryGenerator I.1} ^3=_
  rw [lambdaFactor_generator_span]

end

abbrev CubeLower := {c : LevelLower // c.1 ≠ 0 ∧ ∃ a,c.1=a^3}

def cubeColumnMap (p : Bool × ℕ × GoodIdeal) : CubeLower :=
  ⟨⟨cubeColumn p.1 p.2.1 p.2.2,by
      rw [show cubeColumn p.1 p.2.1 p.2.2=cubeSign p.1*(lambda^(3*(p.2.1+1))*(primaryGenerator p.2.2.1)^3) by
          simp only [cubeColumn,cubeBase,mul_pow,← pow_mul]
          congr 2
          ring]
      exact ((three_dvd_lambda_sq.trans (pow_dvd_pow lambda (by omega))).mul_right _).mul_left _⟩,
    cubeColumn_ne_zero p.1 p.2.1 p.2.2,⟨cubeSign p.1*cubeBase p.2.1 p.2.2,
      cubeColumn_cube p.1 p.2.1 p.2.2⟩⟩

def cubeColumnEquiv : Bool × ℕ × GoodIdeal ≃ CubeLower :=
  Equiv.ofBijective cubeColumnMap ⟨by
      rintro ⟨b,n,I⟩ ⟨d,m,J⟩ h
      have hc : cubeColumn b n I=cubeColumn d m J := congrArg (fun c : CubeLower => c.1.1) h
      have hs := congrArg (fun a : O => Ideal.span {a}) hc
      rw [cubeColumn_span,cubeColumn_span] at hs
      have hr := ideal_pow_injective (by decide) hs
      have he := lambdaFactorMap_bijective.1 (show lambdaFactorMap (n+1,I)=lambdaFactorMap (m+1,J) from Subtype.ext hr)
      have hnm : n=m := by grind
      have hIJ : I=J := congrArg Prod.snd he
      subst m
      subst J
      have hbd : b=d := cubeSign_injective (mul_right_cancel₀
        (pow_ne_zero 3 (cubeBase_ne_zero n I)) hc)
      subst d
      rfl,by
      intro c
      obtain ⟨a,ha⟩ := c.2.2
      let A : NonzeroIdeal := ⟨Ideal.span {a},Ideal.span_singleton_eq_bot.not.mpr (by grind)⟩
      obtain ⟨⟨k,I⟩,hAI⟩ := lambdaFactorMap_bijective.2 A
      have hfact : ramifiedIdeal^k*I.1=Ideal.span {a} := congrArg Subtype.val hAI
      have hla : lambda ∣ a := by
        apply residue_lambda_prime.dvd_of_dvd_pow
        rw [← ha]
        exact ((dvd_pow_self lambda (by decide)).trans lambda_sq_dvd_three).trans c.1.2
      obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by
          intro hk
          apply (goodIdeal_iff_not_ramified I.1).mp I.2
          rwa [show I.1=Ideal.span {a} by simpa only [hk,pow_zero,one_mul] using hfact,Ideal.dvd_iff_le,ramifiedIdeal,Ideal.span_singleton_le_span_singleton])
      obtain ⟨u,hu⟩ := Ideal.span_singleton_eq_span_singleton.mp (show Ideal.span {cubeBase n I}=Ideal.span {a} from (lambdaFactor_generator_span _ I).trans hfact)
      rcases (show (u:O)^3=1 ∨ (u:O)^3= -1 by
          let ζ := IsCyclotomicExtension.zeta_spec 3 ℚ ActualEisensteinCubic.K
          let η : Oˣ := (ζ.toInteger_isPrimitiveRoot.isUnit (by decide)).unit
          have hη : η=omega := rfl
          have hlist : u ∈ ([1,-1,η,-η,η^2,-η^2]) :=
            IsCyclotomicExtension.Rat.Three.Units.mem ζ u
          simp only [List.mem_cons,List.mem_nil_iff,or_false] at hlist
          rcases hlist with h | h | h | h | h | h
          · left; simp [h]
          · right; norm_num [h]
          · left; simpa only [h,hη] using omega_primitive.pow_eq_one
          · right
            rw [h,Units.val_neg,hη]
            have hh := omega_primitive.pow_eq_one
            linear_combination -hh
          · left
            rw [h,Units.val_pow_eq_pow_val,hη,show (omega^2)^3=(omega^3)^2 by ring,omega_primitive.pow_eq_one]
            simp
          · right
            rw [h,Units.val_neg,Units.val_pow_eq_pow_val,hη]
            simp only [neg_pow,show (-1:O)^3= -1 by norm_num,
              show (omega^2)^3=(omega^3)^2 by ring,omega_primitive.pow_eq_one,one_pow,mul_one]) with hu1 | hum1
      · refine ⟨(false,n,I),Subtype.ext (Subtype.ext ?_)⟩
        change cubeColumn false n I=c.1.1
        rw [ha,← hu,mul_pow,hu1,mul_one]
        simp only [cubeColumn,cubeSign,one_mul]
      · refine ⟨(true,n,I),Subtype.ext (Subtype.ext ?_)⟩
        change cubeColumn true n I=c.1.1
        rw [ha,← hu,mul_pow,hum1]
        simp only [cubeColumn,cubeSign]
        ring⟩

section
variable (b : Bool) (n : ℕ) (I : GoodIdeal)

lemma cubeColumn_expanded :
    cubeColumn b n I=lambda^(3*(n+1))*(cubeSign b*primaryGenerator I.1)^3 := by
  simp only [cubeColumn,cubeBase,mul_pow,cubeSign_cube,← pow_mul]
  ring

lemma cubeColumn_arithmetic_sum :
    arithmeticResidueSum 0 (cubeColumn b n I)=
      (3^(3*(n+1))*Ideal.absNorm I.1^2*idealTotient I.1:ℕ) := by
  have hA := arithmeticResidueSum_cube _ (mul_ne_zero (cubeSign_isUnit b).ne_zero (cubeBase_ne_zero n I))
  rw [← cubeColumn_cube] at hA
  rw [hA,cubeColumn_expanded, card_admissible_cube_product (n+1) _ (mul_ne_zero (cubeSign_isUnit b).ne_zero I.2) ((isCoprime_mul_unit_left_left (cubeSign_isUnit b) _ _).mpr
        (primary_coprime_three _ (primaryGenerator_spec I.1 I.2).2)),show Ideal.span {cubeSign b*primaryGenerator I.1}=I.1 by rw [Ideal.span_singleton_mul_left_unit (cubeSign_isUnit b),(primaryGenerator_spec I.1 I.2).1]]

lemma cubeColumn_norm :
    Ideal.absNorm (Ideal.span {cubeColumn b n I})=3^(3*(n+1))*Ideal.absNorm I.1^3 := by
  rw [cubeColumn_span,map_pow,map_mul,map_pow,ramifiedIdeal_absNorm,mul_pow,← pow_mul]
  ring

end

variable (s : ℂ)

def ramifiedRatio  := (3:ℂ)^(3-3*s)

lemma cube_norm_weight_algebra (n N : ℕ) (hN : N ≠ 0) :
    (3^(3*(n+1))*N^3:ℕ) ^(-s) * (3^(3*(n+1))*N^2:ℕ) =
      ramifiedRatio s^(n+1) * N ^(-(3*s-2)) := by
  simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  rw [show ((3:ℂ)^(3*(n+1):ℕ)*(N:ℂ)^3)^(-s)= (3:ℂ)^((3*(n+1):ℕ)* -s)*(N:ℂ)^(3* -s) by
      have hm := Complex.natCast_mul_natCast_cpow (3^(3*(n+1))) (N^3) (-s)
      simp only [Nat.cast_pow,Nat.cast_ofNat] at hm
      rw [hm]
      have h3 : ((3:ℂ)^(3*(n+1):ℕ))^(-s)=(3:ℂ)^((3*(n+1):ℕ)* -s) := by
        simpa only [Nat.cast_ofNat] using
          (Complex.natCast_cpow_natCast_mul 3 (3*(n+1)) (-s)).symm
      have hN' : ((N:ℂ)^3)^(-s)=(N:ℂ)^(3* -s) := by
        simpa only [Nat.cast_ofNat] using (Complex.natCast_cpow_natCast_mul N 3 (-s)).symm
      grind, show (3:ℂ)^(3*(n+1):ℕ)*N^2 = 3^((3*(n+1):ℕ):ℂ)*(N:ℂ)^(2:ℂ) by norm_num only [Complex.cpow_natCast,Complex.cpow_ofNat]]
  calc
    _ = (3:ℂ)^((3*(n+1):ℕ)* -s)*(3:ℂ)^((3*(n+1):ℕ):ℂ) *
        ((N:ℂ)^(3* -s)*(N:ℂ)^(2:ℂ)) := by ring
    _ = (3:ℂ)^((3*(n+1):ℕ)* -s +(3*(n+1):ℕ)) * (N:ℂ)^(3* -s +2) := by
      rw [← Complex.cpow_add _ _ (by norm_num),← Complex.cpow_add _ _ (Nat.cast_ne_zero.mpr hN)]
    _ = ramifiedRatio s^(n+1) * (N:ℂ)^(-(3*s-2)) := by
      unfold ramifiedRatio
      rw [← Complex.cpow_mul_nat]
      grind

lemma cubeColumn_dirichletTerm (b) (n) (I) :
    arithmeticDirichletTerm s 0 (cubeColumnMap (b,n,I)).1 =
      ramifiedRatio s^(n+1) * (idealTotient I.1 *unramifiedNormWeight (3*s-2) I.1) := by
  change (if cubeColumn b n I=0 then 0 else
    (‖eisEmbedding (cubeColumn b n I)‖^2:ℝ)^(-s)*
      arithmeticResidueSum 0 (cubeColumn b n I)) = _
  rw [ite_eq_right (cubeColumn_ne_zero b n I),eisEmbedding_norm_sq_eq_absNorm_span,
    Complex.ofReal_natCast,cubeColumn_norm,cubeColumn_arithmetic_sum,
    unramifiedNormWeight_of_good _ _ I.2]
  calc
    _ = ((3^(3*(n+1))*Ideal.absNorm I.1^3:ℕ):ℂ)^(-s) *
        (3^(3*(n+1))*Ideal.absNorm I.1^2:ℕ) *(idealTotient I.1:ℂ) := by
      push_cast
      ring
    _ = ramifiedRatio s^(n+1)*(Ideal.absNorm I.1:ℂ)^(-(3*s-2)) *(idealTotient I.1:ℂ) := by
      rw [cube_norm_weight_algebra s n _ (Ideal.absNorm_eq_zero_iff.not.mpr (primaryGenerator_ne_zero_ideal I.1 I.2))]
    _ = _ := by ring
