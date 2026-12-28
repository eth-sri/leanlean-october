module

public import OAI.NumberTheory.DirichletL.Dictionary.InverseRawGeometry
public import OAI.NumberTheory.DirichletL.Dictionary.InverseRawRadial
public import OAI.NumberTheory.DirichletL.Inversion.InitialExcludedElement
public import OAI.NumberTheory.DirichletL.Inversion.InitialExcludedOverlap

@[expose] public noncomputable section

namespace OAI

open Filter

open scoped Classical

namespace SevenEighths.DetectorDictionaryInverseRawInitialGates

open HeckeFamily HeckeDyadic HeckeInverseAmplification InverseInitialDetectorSource InverseInitialRawDictionary InverseInitialExcludedPool InverseInitialExcludedOverlap InverseInitialExcludedPolynomial CanonicalRowCompletion ConcretePrimeRowBridge UniqueFactorizationMonoid IdealMobiusDivisorSum DetectorDictionaryInverseRawGeometry

local notation "O"=>HeckeFamily.O

section
variable (data : RowData)

def basePeriod :=(baseCharacter data).period

def excluded:Finset (Ideal O):=reflectionExcludedPrimes (basePeriod data)

def deletedBase :=
  (baseCharacter data).excludePrimes (excluded data) (reflectionExcludedPrimes_prime (basePeriod data))

section
variable (u : NonzeroElement) (I : Ideal O)

theorem actual_row_fixed_base:
    idealCoeff (data.character u) I=idealCoeff (baseCharacter data) I*idealRowHom u.val I:=by
  rw [baseCharacter_coeff]
  rw [HeckeRowClosure.idealCoeff_eq_row data.η (data.character u) data.m data.f u.val (data.character_spec u),
    CanonicalRowCompletion.idealRowHom_argument_mul]
  change idealCoeff data.η I*(CanonicalRowCompletion.idealRowHom (data.m^6*data.f^4) I*
    CanonicalRowCompletion.idealRowHom u.val I)=
    idealCoeff data.η I*CanonicalRowCompletion.idealRowHom (data.m^6*data.f^4) I *
    CanonicalRowCompletion.idealRowHom u.val I
  ring

theorem actual_deleted_row:
    idealCoeff ((data.character u).excludePrimes (excluded data)
      (reflectionExcludedPrimes_prime (basePeriod data))) I=
      idealCoeff (deletedBase data) I*idealRowHom u.val I:=by
  unfold deletedBase excluded
  rw [idealCoeff_excludePrimes,idealCoeff_excludePrimes,actual_row_fixed_base]
  simp

end

end

section
variable (H b Btree cap : ℝ)

def completeCutoff :=⌈max (Btree*H^(cap+1)) (b*H)⌉₊

theorem completeCutoff_tree:
    Btree*H^(cap+1)≤ completeCutoff H b Btree cap :=
  (le_max_left _ _).trans (Nat.le_ceil _)

theorem completeCutoff_columns (D n)(hb:0≤b)(hD:0≤D)
    (hDH:D≤H)(hn:1≤n):b*(D/n)≤ completeCutoff H b Btree cap :=(mul_le_mul_of_nonneg_left (((div_le_iff₀ (zero_lt_one.trans_le hn)).mpr (le_mul_of_one_le_right hD hn)).trans hDH) hb).trans
    ((le_max_right _ _).trans (Nat.le_ceil _))

end

variable (data : RowData)

theorem excluded_divisor_norm(j:Ideal O)
    (hj:j∈idealDivisors (∏P∈excluded data,P)):
    1≤(j.absNorm:ℝ) ∧ j.absNorm ≤((∏P∈excluded data,P).absNorm:ℝ) :=by
  have hP := prime_product_squarefree _ (reflectionExcludedPrimes_prime (basePeriod data))
  have hd := (mem_idealDivisors hP.ne_zero).mp hj
  constructor
  · exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Ideal.absNorm_eq_zero_iff.not.mpr (ne_zero_of_dvd_ne_zero hP.ne_zero hd))
  · exact_mod_cast Nat.le_of_dvd
      (Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr hP.ne_zero)) (map_dvd Ideal.absNorm hd)

theorem shifted_raw_geometry_eventually(c eta)(hc:0<c)(heta:0<eta):
    ∀ᶠH:ℝ in atTop,1<H ∧ ∀D,1≤D→D^(1+c)≤H→
      ∀j∈idealDivisors (∏P∈excluded data,P),
      let r:=Real.logb H (D/ j.absNorm);
      -eta≤r ∧ r≤1-capacityGap c ∧ 2*r≤3-capacityGap c ∧
      H^r=D/ j.absNorm ∧ r+7*eta≤1+7*eta ∧ D≤H :=by
  have ht:∀ᶠH:ℝ in atTop, (∏P∈excluded data,P).absNorm ≤H^eta:=
    (tendsto_rpow_atTop heta).eventually (eventually_ge_atTop _)
  filter_upwards [eventually_gt_atTop 1,ht] with H hH ht
  refine ⟨hH,?_⟩
  intro D hD hcap j hj r
  obtain ⟨hn,hnB⟩:=excluded_divisor_norm data j hj
  have hD0 := zero_lt_one.trans_le hD
  have hn0 := zero_lt_one.trans_le hn
  obtain ⟨hr0,hr1,hr2,hex⟩:=raw_log_capacity H D c hH hD hc hcap
  have hr:r=Real.logb H D-Real.logb H j.absNorm:=
    Real.logb_div hD0.ne' hn0.ne'
  have hnlog:0≤Real.logb H j.absNorm:=
    div_nonneg (Real.log_nonneg hn) (Real.log_pos hH).le
  have hneta:Real.logb H j.absNorm≤eta:=(Real.logb_le_iff_le_rpow hH hn0).mpr (hnB.trans ht)
  refine ⟨by linarith,by linarith,by linarith,
    Real.rpow_logb (zero_lt_one.trans hH) hH.ne' (div_pos hD0 hn0),?_,?_⟩
  · linarith [(capacityGap_pos c hc).le]
  · calc
      D=_:=hex.symm
      _≤_:=Real.rpow_le_rpow_of_exponent_le hH.le (by linarith [(capacityGap_pos c hc).le])
      _=H:=Real.rpow_one _

theorem deleted_row_complete_polynomial(u)
    (W)(H r sigma freq b)(hH:0<H)
    (hW:∀x,W x≠0→x≤b)(Dpool:ℕ)(hbudget:b*H^r≤(Dpool:ℝ)):
    polynomial ((data.character u).excludePrimes (excluded data)
      (reflectionExcludedPrimes_prime (basePeriod data))) true W (H^r) sigma freq=
      InverseInitialConjugateEnergy.originalTotalPolynomial
        (InitialMeanSquare.outsideSquarefreeIdeals (excluded data) Dpool) 1
        (idealCoeff (deletedBase data)).toMonoidHom (fun _=>1)
        (twistedProfile W sigma freq) H r 0 u.val :=by
  let χ:=(data.character u).excludePrimes (excluded data)
    (reflectionExcludedPrimes_prime (basePeriod data))
  let F:=InitialMeanSquare.outsideSquarefreeIdeals (excluded data) Dpool
  rw [polynomial_all_ideals,show ∑'I:Ideal O, moebius I *idealCoeff χ I* (W _*(I.absNorm/H^r:ℝ)^(-HeckeDyadic.shift sigma freq)) = ∑I∈F, moebius I *idealCoeff χ I* (W _*(I.absNorm/H^r:ℝ)^(-HeckeDyadic.shift sigma freq)) by
      apply tsum_eq_sum
      intro I hn
      by_cases hsq:Squarefree I
      · by_cases hout:outside (excluded data) I
        · by_cases hw:W (I.absNorm/H^r)=0
          · grind
          · have hmem:I∈F:=by
              apply Finset.mem_filter.mpr
              refine ⟨mem_outsideIdealsUpTo.mpr ⟨Nat.one_le_iff_ne_zero.mpr (Ideal.absNorm_eq_zero_iff.not.mpr hsq.ne_zero),?_,hout⟩,hsq⟩
              · exact_mod_cast ((div_le_iff₀ (Real.rpow_pos_of_pos hH r)).mp (hW _ hw)).trans hbudget
            grind
        · have hz:=deleted_zero_outside (data.character u) (excluded data)
            (reflectionExcludedPrimes_prime (basePeriod data)) I hout
          grind
      · simp only [moebius_of_not_squarefree hsq,Int.cast_zero,zero_mul],normalization_eq H r hH]
  unfold InverseInitialConjugateEnergy.originalTotalPolynomial
  simp only [add_zero,map_one,mul_one]
  congr 1
  apply Finset.sum_congr rfl
  intro I hI
  rw [actual_deleted_row]
  simp only [twistedProfile,InverseInitialPoissonBridge.heckeIdealCharacter_apply]
  simp
