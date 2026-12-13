module

public import OAI.NumberTheory.DirichletL.Inversion.InitialCanonicalState
public import OAI.NumberTheory.DirichletL.Dictionary.InverseMarkedPadding
public import OAI.NumberTheory.DirichletL.Inversion.InitialExcludedFourier
public import OAI.NumberTheory.DirichletL.Inversion.InitialHighFrequencyTailScale

@[expose] public noncomputable section

namespace OAI.SevenEighths.DetectorDictionaryInverseRawGeometry

section
variable (c : ℝ)

def capacityGap : ℝ:=c/(1+c)

theorem capacityGap_pos (hc : 0<c) : 0<capacityGap c :=
  div_pos hc <| by linarith

theorem capacityGap_lt_one (hc : 0<c) : capacityGap c<1 := by
  apply div_lt_one (by linarith : 0<1+c) |>.mpr
  linarith

end

theorem raw_log_capacity (H D c : ℝ) (hH : 1<H) (hD : 1≤D) (hc : 0<c)
    (hcap : D^(1+c)≤H) :
    0≤Real.logb H D ∧ Real.logb H D≤1-capacityGap c ∧
    2*Real.logb H D≤3-capacityGap c ∧ H^Real.logb H D=D := by
  have hHp :=zero_lt_one.trans hH
  have hDp :=zero_lt_one.trans_le hD
  have hlogH :=Real.log_pos hH
  have hh:=Real.log_le_log (Real.rpow_pos_of_pos hDp <| 1+c) hcap
  rw [Real.log_rpow hDp] at hh
  have hr : Real.logb H D≤1/(1+c) := by
    unfold Real.logb
    apply le_div_iff₀ (by linarith : 0<1+c) |>.mpr
    rw [div_mul_eq_mul_div]
    apply div_le_iff₀ hlogH |>.mpr
    simpa only [mul_div_assoc,mul_comm,mul_left_comm,one_mul] using hh
  have he : 1/(1+c)=1-capacityGap c := by
    unfold capacityGap
    field_simp
    ring
  have hg:=capacityGap_pos c hc |>.le
  exact ⟨div_nonneg (Real.log_nonneg hD) hlogH.le,hr.trans_eq he,
    by linarith [hr.trans_eq he],Real.rpow_logb hHp (ne_of_gt hH) hDp⟩

theorem raw_fixed_reserves (c κ : ℝ) (hc : 0<c) (hκ : 0<κ) :
    ∃η τ π ε : ℝ,0<η ∧ 0<τ ∧ 0<π ∧ 0<ε ∧
      η≤1 ∧ η≤capacityGap c/200 ∧ τ≤capacityGap c/200 ∧
      40*η+π+ε≤κ := by
  let η:=min (capacityGap c/200) <| min (κ/100) <| 1/100
  have hg:=capacityGap_pos c hc
  have hη : 0<η:=lt_min (by positivity)
    <| lt_min (by positivity) <| by norm_num
  have hηg : η≤capacityGap c/200:=min_le_left _ _
  have hηκ : η≤κ/100:=min_le_right _ _ |>.trans <| min_le_left _ _
  have hη1 : η≤1/100:=min_le_right _ _ |>.trans <| min_le_right _ _
  refine ⟨η,η,κ/4,κ/4,hη,hη,by positivity,by positivity,by linarith,hηg,hηg,?_⟩
  linarith

theorem raw_output_budget (H D κ e : ℝ) (hH : 1≤H) (hκ : 0≤κ) (he : e≤κ) :
    H^(1+e)≤H*(H*max 1 D)^κ := by
  have hHp :=zero_lt_one.trans_le hH
  rw [Real.rpow_add hHp,Real.rpow_one]
  apply mul_le_mul_of_nonneg_left _ hHp.le
  exact le_trans (Real.rpow_le_rpow_of_exponent_le hH he)
    <| Real.rpow_le_rpow hHp.le (by nlinarith [le_max_left 1 D]) hκ

end OAI.SevenEighths.DetectorDictionaryInverseRawGeometry

namespace OAI.SevenEighths.DetectorDictionaryInverseRawInitialGates
open scoped Classical Topology
open Filter HeckeFamily HeckeDyadic HeckeInverseAmplification InverseInitialDetectorSource
open InverseInitialRawDictionary InverseInitialRayAttachment InverseInitialExcludedPeriod
open InverseInitialExcludedPool InverseInitialExcludedOverlap InverseInitialExcludedPolynomial
open CanonicalRowCompletion CanonicalCoefficientClass ConcretePrimeRowBridge
open UniqueFactorizationMonoid IdealMobiusDivisorSum DetectorDictionaryInverseRawGeometry

section
variable (data:RowData)

def basePeriod :ℕ:=baseCharacter data |>.period
def excluded :HeckeIdeals:=reflectionExcludedPrimes <| basePeriod data

def deletedBase :Character:=
  baseCharacter data |>.excludePrimes (excluded data) <| reflectionExcludedPrimes_prime <| basePeriod data

theorem basePeriod_ne_zero :basePeriod data≠0:=Nat.ne_of_gt <| Character.period_pos _

theorem basePeriod_le :⟮(basePeriod data:HeckeO)⟯≤(baseCharacter data).modulus:=
  Ideal.span_le.mpr <| Set.singleton_subset_iff.mpr <| Character.period_mem _

theorem raw_base_gates :
    deletedPeriod (basePeriod data)≠0 ∧
    reflectionExcludedPrimes (deletedPeriod <| basePeriod data)=excluded data ∧
    (∀x,‖elementCharacter (idealCoeff <| deletedBase data).toMonoidHom x‖≤1) ∧
    FactorsModulo (fixedBaseConductor <| deletedPeriod <| basePeriod data)
      (elementCharacter (idealCoeff <| deletedBase data).toMonoidHom):=
  deleted_physical_base_gates (baseCharacter data) (basePeriod data)
    (basePeriod_ne_zero data) <| basePeriod_le data

variable (u:NonzeroElement) (I:HeckeIdeal)

theorem actual_row_fixed_base :
    idealCoeff (data.character u) I=idealCoeff (baseCharacter data) I*idealRowHom u.val I:=by
  rw [baseCharacter_coeff]
  exact fixedBase_row data.η (data.character u) data.m data.f u.val (data.character_spec u) I

theorem actual_deleted_row :
    idealCoeff (data.character u |>.excludePrimes (excluded data)
      <| reflectionExcludedPrimes_prime <| basePeriod data) I=
      idealCoeff (deletedBase data) I*idealRowHom u.val I:=by
  unfold deletedBase excluded
  rw [idealCoeff_excludePrimes,idealCoeff_excludePrimes,actual_row_fixed_base]
  split_ifs <;> simp

end

section
variable (H b Btree cap:ℝ)

def completeCutoff :ℕ:=⌈max (Btree*H^(cap+1)) (b*H)⌉₊

theorem completeCutoff_tree :
    Btree*H^(cap+1)≤(completeCutoff H b Btree cap:ℝ):=
  le_max_left _ _ |>.trans <| Nat.le_ceil _

end

theorem completeCutoff_columns (H b Btree cap D n:ℝ)(hb:0≤b)(hD:0≤D)
    (hDH:D≤H)(hn:1≤n):b*(D/n)≤(completeCutoff H b Btree cap:ℝ):=by
  have hn0 :=zero_lt_one.trans_le hn
  exact mul_le_mul_of_nonneg_left (div_le_iff₀ hn0 |>.mpr (le_mul_of_one_le_right hD hn) |>.trans hDH) hb |>.trans
    <| le_max_right _ _ |>.trans <| Nat.le_ceil _

variable (data:RowData)

theorem excluded_divisor_norm (j:HeckeIdeal)
    (hj:j∈idealDivisors (∏P∈excluded data,P)):
    1≤𝒩 j ∧ 𝒩 j≤𝒩 (∏P∈excluded data,P):=by
  have hP :=
    prime_product_squarefree _ <| reflectionExcludedPrimes_prime <| basePeriod data
  have hd :=mem_idealDivisors hP.ne_zero |>.mp hj
  have hj0:=ne_zero_of_dvd_ne_zero hP.ne_zero hd
  constructor
  · exact_mod_cast Nat.one_le_iff_ne_zero.mpr <| Ideal.absNorm_eq_zero_iff.not.mpr hj0
  · exact_mod_cast Nat.le_of_dvd
      (Nat.pos_of_ne_zero <| Ideal.absNorm_eq_zero_iff.not.mpr hP.ne_zero) <| map_dvd Ideal.absNorm hd

theorem shifted_raw_geometry_eventually (c eta:ℝ)(hc:0<c)(heta:0<eta):
    ∀ᶠH:ℝ in atTop,1<H ∧ ∀D:ℝ,1≤D→D^(1+c)≤H→
      ∀j∈idealDivisors <| ∏P∈excluded data,P,
      let r:=Real.logb H <| D/𝒩 j;
      -eta≤r ∧ r≤1-capacityGap c ∧ 2*r≤3-capacityGap c ∧
      H^r=D/𝒩 j ∧ r+7*eta≤1+7*eta ∧ D≤H:=by
  have ht:∀ᶠH:ℝ in atTop,𝒩 (∏P∈excluded data,P)≤H^eta:=
    tendsto_rpow_atTop heta |>.eventually <| eventually_ge_atTop _
  filter_upwards [eventually_gt_atTop (1:ℝ),ht] with H hH ht
  refine ⟨hH,?_⟩
  intro D hD hcap j hj r
  obtain ⟨hn,hnB⟩:=excluded_divisor_norm data j hj
  have hH0:0<H:=zero_lt_one.trans hH
  have hD0:0<D:=zero_lt_one.trans_le hD
  have hn0:0<𝒩 j:=zero_lt_one.trans_le hn
  obtain ⟨hr0,hr1,hr2,hex⟩:=raw_log_capacity H D c hH hD hc hcap
  have hr:r=Real.logb H D-Real.logb H 𝒩 j:=
    Real.logb_div hD0.ne' hn0.ne'
  have hnlog:0≤Real.logb H 𝒩 j:=
    div_nonneg (Real.log_nonneg hn) (Real.log_pos hH).le
  have hneta:Real.logb H 𝒩 j≤eta:=by
    exact Real.logb_le_iff_le_rpow hH hn0 |>.mpr <| hnB.trans ht
  have hrlo:-eta≤r:=by rw [hr];linarith
  have hrup:r≤1-capacityGap c:=by rw [hr];linarith
  refine ⟨hrlo,hrup,by rw [hr];linarith,
    Real.rpow_logb hH0 hH.ne' <| div_pos hD0 hn0,?_,?_⟩
  · linarith [(capacityGap_pos c hc).le]
  · calc
      D=H^Real.logb H D:=hex.symm
      _≤H^1:=Real.rpow_le_rpow_of_exponent_le hH.le <| by linarith [(capacityGap_pos c hc).le]
      _=H:=Real.rpow_one _

theorem deleted_row_complete_polynomial (u:NonzeroElement)
    (W:ℝ→ℂ)(H r sigma freq b:ℝ)(hH:0<H)
    (hW:∀x,W x≠0→x≤b)(Dpool:ℕ)(hbudget:b*H^r≤(Dpool:ℝ)):
    polynomial (data.character u |>.excludePrimes (excluded data)
      <| reflectionExcludedPrimes_prime <| basePeriod data) true W (H^r) sigma freq=
      InverseInitialConjugateEnergy.originalTotalPolynomial
        (InitialMeanSquare.outsideSquarefreeIdeals (excluded data) Dpool) 1
        (idealCoeff <| deletedBase data).toMonoidHom (fun _=>1)
        (twistedProfile W sigma freq) H r 0 u.val:=by
  let χ:=data.character u |>.excludePrimes (excluded data)
    <| reflectionExcludedPrimes_prime <| basePeriod data
  let F:=InitialMeanSquare.outsideSquarefreeIdeals (excluded data) Dpool
  have hs:(∑'I:HeckeIdeal,(moebius I:ℂ)*idealCoeff χ I*
      (W (𝒩 I/H^r)*((𝒩 I/H^r:ℝ):ℂ)^(-HeckeDyadic.shift sigma freq)))=
      ∑I∈F,(moebius I:ℂ)*idealCoeff χ I*
        (W (𝒩 I/H^r)*((𝒩 I/H^r:ℝ):ℂ)^(-HeckeDyadic.shift sigma freq)):=by
    apply tsum_eq_sum
    intro I hn
    by_cases hsq:Squarefree I
    · by_cases hout:outside (excluded data) I
      · by_cases hw:W (𝒩 I/H^r)=0
        · simp only [hw,zero_mul,mul_zero]
        · have hmem:I∈F:=by
            apply Finset.mem_filter.mpr
            refine ⟨mem_outsideIdealsUpTo.mpr ⟨?_,?_,hout⟩,hsq⟩
            · exact Nat.one_le_iff_ne_zero.mpr <| Ideal.absNorm_eq_zero_iff.not.mpr hsq.ne_zero
            · exact_mod_cast (div_le_iff₀ (Real.rpow_pos_of_pos hH r) |>.mp (hW _ hw) |>.trans hbudget)
          exact False.elim <| hn hmem
      · simp only [χ,deleted_zero_outside (data.character u) (excluded data)
            (reflectionExcludedPrimes_prime <| basePeriod data) I hout,mul_zero,zero_mul]
    · simp [*]
  rw [polynomial_all_ideals,hs,normalization_eq H r hH]
  unfold InverseInitialConjugateEnergy.originalTotalPolynomial
  simp only [add_zero,map_one,mul_one]
  congr 1
  apply Finset.sum_congr rfl
  intro I hI
  rw [actual_deleted_row]
  rfl

theorem raw_complete_pool (H D c b Btree cap:ℝ)
    (hH:1<H)(hD:1≤D)(hc:0<c)(hcap:D^(1+c)≤H)(hb:0≤b)
    (W:ℝ→ℂ)(hW:∀x,W x≠0→x≤b):
    Btree*H^(cap+1)≤(completeCutoff H b Btree cap:ℝ) ∧
    ∀j∈idealDivisors <| ∏P∈excluded data,P,∀u:NonzeroElement,∀sigma freq:ℝ,
      polynomial (data.character u |>.excludePrimes (excluded data)
        <| reflectionExcludedPrimes_prime <| basePeriod data) true W
        (D/𝒩 j) sigma freq=
      InverseInitialConjugateEnergy.originalTotalPolynomial
        (InitialMeanSquare.outsideSquarefreeIdeals (excluded data)
          <| completeCutoff H b Btree cap) 1
        (idealCoeff <| deletedBase data).toMonoidHom (fun _=>1)
        (twistedProfile W sigma freq) H (Real.logb H <| D/𝒩 j) 0 u.val:=by
  refine ⟨completeCutoff_tree _ _ _ _,?_⟩
  intro j hj u sigma freq
  have hn:= excluded_divisor_norm data j hj |>.1
  have hH0 :=zero_lt_one.trans hH
  have hD0 :=zero_lt_one.trans_le hD
  have hex:=Real.rpow_logb hH0 hH.ne' <| div_pos hD0 <| zero_lt_one.trans_le hn
  obtain ⟨_,hr,_,heD⟩:=raw_log_capacity H D c hH hD hc hcap
  have hDH:D≤H:=le_of_eq_of_le heD.symm <| le_of_le_of_eq (Real.rpow_le_rpow_of_exponent_le hH.le
        <| by linarith [(capacityGap_pos c hc).le]) <| Real.rpow_one _
  simpa only [hex] using deleted_row_complete_polynomial data u W H
    (Real.logb H <| D/𝒩 j) sigma freq b hH0 hW _ <| by
      rw [hex]
      exact completeCutoff_columns H b Btree cap D _ hb hD0.le hDH hn

end OAI.SevenEighths.DetectorDictionaryInverseRawInitialGates

namespace OAI.SevenEighths.DetectorDictionaryInverseRawConjugateGates
open scoped Classical
open CanonicalRowCompletion HeckeFamily HeckeInverseAmplification InverseInitialConjugateEnergy
open InverseInitialRayAttachment InverseInitialExcludedPeriod CanonicalCoefficientClass
open DetectorDictionaryInverseRawInitialGates InverseInitialExcludedPool
open InverseInitialExcludedOverlap InverseMoment

section
variable (η:HeckeIdeal→*ℂ)

theorem conjugate_element_apply (x:HeckeO):
    elementCharacter (conjugateIdealCharacter η) x=star (elementCharacter η x):=rfl

theorem conjugate_element_factors (Q:HeckeIdeal)
    (h:FactorsModulo Q <| elementCharacter η):
    FactorsModulo Q <| elementCharacter <| conjugateIdealCharacter η:=fun x y hxy => congrArg star <| h x y hxy

theorem conjugate_element_norm (x:HeckeO):
    ‖elementCharacter (conjugateIdealCharacter η) x‖=‖elementCharacter η x‖:=by
  rw [conjugate_element_apply,norm_star]

end

theorem raw_conjugate_base_gates (data:RowData):
    deletedPeriod (basePeriod data)≠0 ∧
    reflectionExcludedPrimes (deletedPeriod <| basePeriod data)=excluded data ∧
    (∀x,‖elementCharacter (conjugateIdealCharacter
      (idealCoeff <| deletedBase data).toMonoidHom) x‖≤1) ∧
    FactorsModulo (fixedBaseConductor <| deletedPeriod <| basePeriod data)
      (elementCharacter <| conjugateIdealCharacter (idealCoeff <| deletedBase data).toMonoidHom):=by
  obtain ⟨hq,he,hn,hp⟩:=raw_base_gates data
  refine ⟨hq,he,?_,conjugate_element_factors _ _ hp⟩
  intro x
  rw [conjugate_element_norm]
  exact hn x

theorem raw_conjugate_zero_outside (data:RowData)(I:HeckeIdeal)
    (hI:¬outside (excluded data) I):
    conjugateIdealCharacter (idealCoeff <| deletedBase data).toMonoidHom I=0:=by
  change star (idealCoeff (deletedBase data) I)=0
  rw [show idealCoeff (deletedBase data) I=0 from
    deleted_zero_outside (InverseInitialDetectorSource.baseCharacter data)
      (excluded data) (reflectionExcludedPrimes_prime <| basePeriod data) I hI,star_zero]

theorem childLogTest_conjugate (W:ℝ→ℂ)(θ:ℝ):
    (fun x=>star <| childLogTest W θ x)=childLogTest (fun x=>star <| W x) (-θ):=by
  funext x
  simp only [childLogTest,star_mul,SecondPassIntegration.logPhase_conjugate]
  ring

end OAI.SevenEighths.DetectorDictionaryInverseRawConjugateGates
