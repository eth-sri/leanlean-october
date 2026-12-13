module

public import OAI.NumberTheory.DirichletL.Eisenstein.PrimeRecurrence

@[expose] public noncomputable section

namespace OAI.CubicEisenstein

section
open MulChar AddChar Filter Asymptotics MeasureTheory
open scoped Topology
open Real
open scoped FourierTransform SchwartzMap
open Finset Complex
open scoped Classical
open ActualEisensteinCubic ShortDraftLatticeCount EisensteinEmbedding ConcreteTraceCRT
open scoped LSeries.notation ArithmeticFunction.Moebius
open Ideal NumberField RingOfIntegers UniqueFactorizationMonoid
open scoped ContDiff
open Set

section
open scoped MatrixGroups

section
open CubicJacobiGlobal

variable (p:Eis) (hp:Prime p) (hprimary:lambda^2∣p-1)
include hp hprimary

section
variable (s:ℂ) (hs:2<s.re) (h:Eis) (hph:¬p∣h)
include hs hph

lemma unramifiedCubicGaussSeries_prime_two_power :
    unramifiedCubicGaussSeries s (h*p^2)=
      (1-(Ideal.absNorm ⟮p⟯:ℂ)^2*
        ((Ideal.absNorm ⟮p⟯:ℂ)^(-s))^3)*
        unramifiedPrimeDeletedSeries p s (h*p^2) := by
  have he:=unramifiedCubicGaussSeries_prime_finite p hp hprimary s hs h hph 2
  have hg1:cubicUnitGaussSum (h*p^2) p=0:=by
    rw [cubicUnitGaussSum_frequency_dvd _ p hp.ne_zero
      <| dvd_pow_self p (by decide : (2:ℕ)≠0) |>.trans <| dvd_mul_left (p^2) h]
    simpa using cubicUnitGaussSum_prime_power_zero p hp hprimary 0
  have hg2:cubicUnitGaussSum (h*p^2) (p^2)=0:=by
    rw [cubicUnitGaussSum_frequency_dvd _ (p^2) (pow_ne_zero _ hp.ne_zero) <| dvd_mul_left (p^2) h]
    simpa using cubicUnitGaussSum_prime_power_zero p hp hprimary 1
  have hg3:cubicUnitGaussSum (h*p^2) (p^3)= -(Ideal.absNorm ⟮p⟯:ℂ)^2:=by
    have hh:=cubicUnitGaussSum_prime_power_lift p hp hprimary 2 h
    rw [primeCubicGauss_trivial_nonzero p hp hprimary 3 (dvd_refl 3) h hph] at hh
    simpa only [mul_comm (p^2) h,mul_neg_one] using hh
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,pow_zero,pow_one,
    cubicUnitGaussSum_one,mul_one,one_mul,hg1,hg2,hg3,mul_zero,zero_mul,add_zero] at he
  rw [unramifiedPrimeDeletedSeries_cube_shift p hp] at he
  exact he.trans <| by ring

lemma unramifiedCubicGaussSeries_square_cube :
    unramifiedCubicGaussSeries s (h*p^5)=
      (1+(Ideal.absNorm ⟮p⟯:ℂ)^3*
        ((Ideal.absNorm ⟮p⟯:ℂ)^(-s))^3)*
        unramifiedCubicGaussSeries s (h*p^2) := by
  have he:=unramifiedCubicGaussSeries_cube_step p hp hprimary s hs h hph 2
  rw [←unramifiedCubicGaussSeries_prime_two_power p hp hprimary s hs h hph] at he
  grind

end

variable (h:Eis) (hph:¬p∣h)
include hph

theorem unramifiedGaussResidue_square_cube :
    unramifiedGaussResidue (h*p^5)=
      (1+(Ideal.absNorm ⟮p⟯:ℂ)⁻¹)*unramifiedGaussResidue (h*p^2) := by
  let A:ℂ→ℂ:=fun s=>1+(Ideal.absNorm ⟮p⟯:ℂ)^3*
    ((Ideal.absNorm ⟮p⟯:ℂ)^(-s))^3
  have hA (s:ℂ):AnalyticAt ℂ A s:=analyticAt_const.add
    <| analyticAt_const.mul <| gaussPrimeWeight_analytic p hp s |>.pow 3
  have he:=unramifiedGaussResidue_of_initial_relation (h*p^5) (h*p^2) 0 A (fun _=>0)
    (fun s _=>hA s) (fun _ _=>analyticAt_const) (hA _).continuousAt continuousAt_const
    fun s hs _=>by simpa only [A,zero_mul,add_zero] using
      unramifiedCubicGaussSeries_square_cube p hp hprimary s (by linarith) h hph
  dsimp only [A] at he
  rw [gaussPrimeWeight_center p hp] at he
  simpa using he

lemma principalResidueTerm_square_cube (u:Eisˣ) (n:ℕ) :
    principalResidueTerm (h*p^5) u n=
      (1+(Ideal.absNorm ⟮p⟯:ℂ)⁻¹)*principalResidueTerm (h*p^2) u n := by
  let c:=u.val*lambda^(n+2)
  have hA:=arithmeticResidueSum_frequency_cube (h*p^2) c p
    (ramifiedElement_ne_zero u <| n+2) (ramifiedElement_level u (n+2) <| by omega) hprimary
    (ramified_primary_coprime u (n+2) p hprimary).of_mul_left_right
  have hfreq :=ramified_prime_frequency_not_dvd h p hp hprimary hph u <| n+2
  rw [show h*p^2*p^3=h*p^5 by ring] at hA
  change _*arithmeticResidueSum (h*p^5) c*unramifiedGaussResidue (h*p^5*(9*c))=_
  rw [hA,show h*p^5*(9*c)=h*(9*c)*p^5 by ring,
    unramifiedGaussResidue_square_cube p hp hprimary (h*(9*c)) hfreq]
  change _=(1+(Ideal.absNorm ⟮p⟯:ℂ)⁻¹)*
    (((3^(n+2):ℕ):ℂ)^(-(4/3:ℂ))*arithmeticResidueSum (h*p^2) c*
      unramifiedGaussResidue (h*p^2*(9*c)))
  ring

lemma principalArithmeticResidue_square_cube :
    principalArithmeticResidue (h*p^5)=
      (1+(Ideal.absNorm ⟮p⟯:ℂ)⁻¹)*principalArithmeticResidue (h*p^2) := by
  have hh:h≠0:=fun he=>hph <| he▸dvd_zero p
  let N:=max (ramifiedFrequencyBound (h*p^5)+1) <| ramifiedFrequencyBound (h*p^2)+1
  rw [principalArithmeticResidue_eq_sum (h*p^5) (mul_ne_zero hh <| pow_ne_zero _ hp.ne_zero) N <| le_max_left _ _,
    principalArithmeticResidue_eq_sum (h*p^2) (mul_ne_zero hh <| pow_ne_zero _ hp.ne_zero) N <| le_max_right _ _]
  simp_rw [principalResidueTerm_square_cube p hp hprimary h hph,←Finset.mul_sum]
  ring

theorem sourceArithmeticResidue_square_cube :
    sourceArithmeticResidue (h*p^5)=
      (1+(Ideal.absNorm ⟮p⟯:ℂ)⁻¹)*sourceArithmeticResidue (h*p^2) := by
  have hm:ShortDraftTrace.breveE (cuspFrequency <| h*p^5)=
      ShortDraftTrace.breveE (cuspFrequency <| h*p^2):=by
    rw [show h*p^5=h*p^2*p*p*p by ring,
      sourceRayPhase_mul_primary _ p hprimary,sourceRayPhase_mul_primary _ p hprimary,
      sourceRayPhase_mul_primary _ p hprimary]
  have hp9:¬p∣9*h:=by
    simpa only [Units.val_one,pow_zero,one_mul,mul_one,mul_comm 9 h] using (ramified_prime_frequency_not_dvd h p hp hprimary hph (1:Eisˣ) 0)
  simp only [sourceArithmeticResidue,hm]
  split_ifs
  · rw [principalArithmeticResidue_square_cube p hp hprimary h hph,
      show 9*(h*p^5)=9*h*p^5 by ring,
      unramifiedGaussResidue_square_cube p hp hprimary (9*h) hp9,
      show 9*(h*p^2)=9*h*p^2 by ring]
    ring
  · ring

end

section
open CubicJacobiGlobal

variable (p:Eis) (hp:Prime p) (hprimary:lambda^2∣p-1) (h:Eis)
include hp hprimary

lemma sourceArithmeticResidue_prime_pow_mod (hh:h≠0) (n:ℕ) :
    sourceArithmeticResidue (h*p^n)=sourceArithmeticResidue (h*p^(n%3)) := by
  induction n using Nat.strong_induction_on with
  | h n ih=>
    by_cases hn:n<3
    · rw [Nat.mod_eq_of_lt hn]
    · have hn3:3≤n:=by omega
      rw [show h*p^n=h*p^(n-3)*p^3 by rw [mul_assoc,←pow_add,Nat.sub_add_cancel hn3],sourceArithmeticResidue_prime_cube p hp hprimary _ <| mul_ne_zero hh <| pow_ne_zero _ hp.ne_zero,
        ih (n-3) <| by omega]
      rw [show (n-3)%3=n%3 by omega]

variable (hph:¬p∣h)
include hph

theorem sourceArithmeticResidue_prime_square :
    sourceArithmeticResidue (h*p^2)=0 := by
  have hh:h≠0:=fun he=>hph <| he▸dvd_zero p
  have he:=sourceArithmeticResidue_square_cube p hp hprimary h hph
  rw [show h*p^5=h*p^2*p^3 by ring,
    sourceArithmeticResidue_prime_cube p hp hprimary _ <| mul_ne_zero hh <| pow_ne_zero _ hp.ne_zero] at he
  have hq:(Ideal.absNorm ⟮p⟯:ℂ)≠0:=Nat.cast_ne_zero.mpr
    <| Ideal.absNorm_eq_zero_iff.not.mpr <| Ideal.span_singleton_eq_bot.not.mpr hp.ne_zero
  grind

theorem sourceArithmeticResidue_prime_factor :
    sourceArithmeticResidue (h*p)=
      (Ideal.absNorm ⟮p⟯:ℂ)^(-(2/3:ℂ))*
        primeCubicGauss p hp hprimary 2 (9*h)*sourceArithmeticResidue h := by
  have hh:h≠0:=fun he=>hph <| he▸dvd_zero p
  have hrec:=sourceArithmeticResidue_prime_recurrence p hp hprimary h hph
  rw [sourceArithmeticResidue_prime_cube p hp hprimary h hh] at hrec
  have hrel:(Ideal.absNorm ⟮p⟯:ℂ)^(-(4/3:ℂ))*
      primeCubicGauss p hp hprimary 1 (9*h)*sourceArithmeticResidue (h*p)=
      (Ideal.absNorm ⟮p⟯:ℂ)⁻¹*sourceArithmeticResidue h:=by
    linear_combination hrec
  have hp9:¬p∣9*h:=by
    simpa only [Units.val_one,pow_zero,one_mul,mul_one,mul_comm 9 h] using (ramified_prime_frequency_not_dvd h p hp hprimary hph (1:Eisˣ) 0)
  have hG:=primeCubicGauss_one_mul_two p hp hprimary (9*h) hp9
  let q :=(Ideal.absNorm ⟮p⟯:ℂ)
  have hq:q≠0:=Nat.cast_ne_zero.mpr
    <| Ideal.absNorm_eq_zero_iff.not.mpr <| Ideal.span_singleton_eq_bot.not.mpr hp.ne_zero
  have hpower:q^(-(2/3:ℂ))*q^(-(4/3:ℂ))*q^2=1:=by
    rw [←Complex.cpow_add _ _ hq,←Complex.cpow_natCast q 2,
      ←Complex.cpow_add _ _ hq]
    norm_num
  grind

theorem sourceArithmeticResidue_prime_power_table (n:ℕ) :
    sourceArithmeticResidue (h*p^n)=
      if n%3=0 then sourceArithmeticResidue h
      else if n%3=1 then
        (Ideal.absNorm ⟮p⟯:ℂ)^(-(2/3:ℂ))*
          primeCubicGauss p hp hprimary 2 (9*h)*sourceArithmeticResidue h
      else 0 := by
  rw [sourceArithmeticResidue_prime_pow_mod p hp hprimary h (fun he=>hph <| he▸dvd_zero p) n]
  split_ifs with h0 h1
  · simp only [h0,pow_zero,mul_one]
  · simp only [h1,pow_one]
    apply sourceArithmeticResidue_prime_factor <;> assumption
  · rw [show n%3=2 by omega,sourceArithmeticResidue_prime_square p hp hprimary h hph]

end

section
open CubicJacobiGlobal

section
variable (p:Eis) (hp:Prime p) (hprimary:lambda^2∣p-1)

lemma primeCubicMulChar_inverse :
    (primeCubicMulChar p hp hprimary)⁻¹=primeCubicMulChar p hp hprimary^2 := by
  apply inv_eq_of_mul_eq_one_right
  simpa only [←pow_succ'] using primeCubicMulChar_cube p hp hprimary

lemma primeCubicGauss_two_eq_star (h:Eis) :
    primeCubicGauss p hp hprimary 2 h=star (primeCubicGauss p hp hprimary 1 h) := by
  let :=PrincipalIdealRing.isMaximal_of_irreducible hp.irreducible
  let:Field <| Eis⧸⟮p⟯:=Ideal.Quotient.field _
  let:Fintype <| Eis⧸⟮p⟯:=Fintype.ofFinite _
  rw [primeCubicGauss_eq_gaussSum,primeCubicGauss_eq_gaussSum,pow_one,star_gaussSum_eq,
    primeCubicMulChar_inverse]
  have he:=mul_gaussSum_inv_eq_gaussSum
    (primeCubicMulChar p hp hprimary^2) <| quotientTrace p hp.ne_zero |>.mulShift <| Ideal.Quotient.mk _ h
  rw [show (primeCubicMulChar p hp hprimary^2) (-1 : Eis⧸⟮p⟯)=1 by
    rw [MulChar.pow_apply' _ (by decide : (2:ℕ)≠0),←map_pow]
    norm_num,one_mul] at he
  exact he.symm

lemma primeCubicGauss_two_twist (h:Eis) (hph:¬p∣h) :
    primeCubicGauss p hp hprimary 2 h=eisEmbedding (symbol h p)*primeCubicGauss p hp hprimary 2 1 := by
  have hcop :=hp.coprime_iff_not_dvd.mpr hph
  have he:=cubicUnitGaussSum_frequency_twist (1:Eis) p h hp.ne_zero hprimary hcop
  simp only [one_mul,←primeCubicGauss_one_eq p hp hprimary] at he
  have hs:(eisEmbedding <| symbol h p)^3=1:=by
    rw [←map_pow,symbol_cube_of_isCoprime h p hprimary hcop.symm,map_one]
  have hstar:star (eisEmbedding <| symbol h p)*eisEmbedding (symbol h p)=1:=by
    have hn:‖eisEmbedding <| symbol h p‖=1:=by
      have hn:=congrArg norm hs
      simp only [norm_pow,norm_one] at hn
      exact (pow_left_inj₀ (norm_nonneg _) zero_le_one (by decide : (3:ℕ)≠0)).mp <| by simpa using hn
    rw [mul_comm]
    simpa only [Complex.star_def,Complex.normSq_eq_norm_sq,hn,one_pow,Complex.ofReal_one] using Complex.mul_conj <| eisEmbedding <| symbol h p
  have hconj:=congrArg star he
  simp only [star_mul,←primeCubicGauss_two_eq_star] at hconj
  grind

end

lemma cubicBesselNormalizer_mul (h p:Eis) :
    cubicBesselNormalizer (h*p)=(‖eisEmbedding p‖:ℂ)^(1/3:ℂ)*cubicBesselNormalizer h := by
  have hfreq:‖cuspFrequency <| h*p‖=‖cuspFrequency h‖*‖eisEmbedding p‖:=by
    rw [cuspFrequency_mul_right,norm_mul]
  have he:(2*Real.pi*‖cuspFrequency <| h*p‖:ℂ)=
      (‖eisEmbedding p‖:ℂ)*((2*Real.pi*‖cuspFrequency h‖:ℝ):ℂ):=by rw [hfreq];push_cast;ring
  unfold cubicBesselNormalizer
  rw [he,Complex.mul_cpow_ofReal_nonneg (norm_nonneg _) <| by positivity]
  push_cast
  ring

lemma prime_normalizer_powers (p:Eis) (hp:p≠0) :
    (‖eisEmbedding p‖:ℂ)^(1/3:ℂ)*(Ideal.absNorm ⟮p⟯:ℂ)^(-(2/3:ℂ))=
      (‖eisEmbedding p‖:ℂ)⁻¹ := by
  have hr :=Complex.ofReal_ne_zero.mpr <| norm_ne_zero_iff.mpr <| eisEmbedding_ne_zero hp
  rw [←Complex.ofReal_natCast,←eisEmbedding_norm_sq_eq_absNorm_span,pow_two,
    Complex.ofReal_mul,Complex.mul_cpow_ofReal_nonneg (norm_nonneg _) <| norm_nonneg _,
    ←mul_assoc,←Complex.cpow_add _ _ hr,←Complex.cpow_add _ _ hr]
  convert Complex.cpow_neg_one (‖eisEmbedding p‖:ℂ) using 1 ; congr 1 ; norm_num

theorem sourceResidualFourierCoefficient_prime_factor (p:Eis) (hp:Prime p)
    (hprimary:lambda^2∣p-1) (h:Eis) (hph:¬p∣h) :
    sourceResidualFourierCoefficient (h*p)=
      primeCubicGauss p hp hprimary 2 (9*h)/(‖eisEmbedding p‖:ℂ)*sourceResidualFourierCoefficient h := by
  rw [sourceResidualFourierCoefficient,cubicBesselNormalizer_mul,
    sourceArithmeticResidue_prime_factor p hp hprimary h hph,sourceResidualFourierCoefficient]
  trans (‖eisEmbedding p‖:ℂ)^(1/3:ℂ)*(Ideal.absNorm ⟮p⟯:ℂ)^(-(2/3:ℂ))*
      primeCubicGauss p hp hprimary 2 (9*h)*(cubicBesselNormalizer h*sourceArithmeticResidue h)
  · ring
  · rw [prime_normalizer_powers p hp.ne_zero];ring

end

section
open CubicJacobiGlobal

def normalizedCubicUnitGauss (n:Eis) : ℂ :=
  cubicUnitGaussSum 1 n/(‖eisEmbedding n‖:ℂ)

@[simp] lemma normalizedCubicUnitGauss_one : normalizedCubicUnitGauss 1=1 := by
  simp [normalizedCubicUnitGauss]

lemma cubicSymbol_star_mul (a b:Eis) (hb:lambda^2∣b-1) (hab:IsCoprime a b) :
    star (eisEmbedding <| symbol a b)*eisEmbedding (symbol a b)=1 := by
  have hc:(eisEmbedding <| symbol a b)^3=1:=by
    rw [←map_pow,symbol_cube_of_isCoprime a b hb hab,map_one]
  have hn:‖eisEmbedding <| symbol a b‖=1:=by
    apply (pow_left_inj₀ (norm_nonneg _) zero_le_one (by decide : (3:ℕ)≠0)).mp
    simpa only [norm_pow,norm_one,one_pow] using congrArg norm hc
  rw [mul_comm]
  simpa only [Complex.star_def,Complex.normSq_eq_norm_sq,hn,one_pow,Complex.ofReal_one] using
    Complex.mul_conj <| eisEmbedding <| symbol a b

lemma normalizedCubicUnitGauss_coprime_product (a b:Eis) (ha:a≠0) (hb:b≠0)
    (hap:lambda^2∣a-1) (hbp:lambda^2∣b-1) (hab:IsCoprime a b) :
    star (normalizedCubicUnitGauss <| a*b)=
      eisEmbedding (symbol a b)*star (normalizedCubicUnitGauss a)*star (normalizedCubicUnitGauss b) := by
  have hG:=cubicUnitGaussSum_coprime_product 1 a b ha hb hap hbp hab
  simp only [one_mul] at hG
  have ht:=cubicUnitGaussSum_frequency_twist 1 b a hb hbp hab.symm
  simp only [one_mul] at ht
  have hN:eisEmbedding (symbol a b)*normalizedCubicUnitGauss (a*b)=
      normalizedCubicUnitGauss a*normalizedCubicUnitGauss b:=by
    unfold normalizedCubicUnitGauss
    rw [hG,map_mul,norm_mul,Complex.ofReal_mul]
    trans cubicUnitGaussSum 1 a*(eisEmbedding (symbol a b)*cubicUnitGaussSum a b)/
        ((‖eisEmbedding a‖:ℂ)*(‖eisEmbedding b‖:ℂ))
    · ring
    · rw [ht];ring
  have hs:=congrArg star hN
  simp only [star_mul] at hs
  have hc:=cubicSymbol_star_mul a b hbp hab
  grind

lemma sourceResidualFourierCoefficient_prime_normalized (p:Eis) (hp:Prime p)
    (hprimary:lambda^2∣p-1) (h:Eis) (hph:¬p∣h) :
    sourceResidualFourierCoefficient (h*p)=
      eisEmbedding (symbol (9*h) p)*star (normalizedCubicUnitGauss p)*sourceResidualFourierCoefficient h := by
  have hp9:¬p∣9*h:=by
    simpa only [Units.val_one,pow_zero,one_mul,mul_one,mul_comm 9 h] using (ramified_prime_frequency_not_dvd h p hp hprimary hph (1:Eisˣ) 0)
  rw [sourceResidualFourierCoefficient_prime_factor p hp hprimary h hph,
    primeCubicGauss_two_twist p hp hprimary (9*h) hp9,primeCubicGauss_two_eq_star,
    normalizedCubicUnitGauss,←primeCubicGauss_one_eq p hp hprimary,
    star_div₀,Complex.star_def,Complex.conj_ofReal]
  ring

section
variable {ι:Type*} (s:Finset ι) (p:ι→Eis)

lemma primary_finset_product
    (hp:∀i∈s,lambda^2∣p i-1) : lambda^2∣(∏i∈s,p i)-1 := by
  classical
  induction s using Finset.induction_on with
  | empty=>simp
  | @insert i s hi ih=>
    rw [Finset.prod_insert hi]
    exact primary_mul _ _ (hp i <| Finset.mem_insert_self _ _)
      <| ih fun j hj=>hp j <| Finset.mem_insert_of_mem hj

theorem sourceResidualFourierCoefficient_prime_product (hp:∀i∈s,Prime (p i))
    (hprimary:∀i∈s,lambda^2∣p i-1)
    (hpair:∀i∈s,∀j∈s,i≠j→IsCoprime (p i) (p j))
    (h:Eis) (hph:∀i∈s,¬p i∣h) :
    sourceResidualFourierCoefficient (h*(∏i∈s,p i))=
      eisEmbedding (symbol (9*h) <| ∏i∈s,p i)*
        star (normalizedCubicUnitGauss <| ∏i∈s,p i)*sourceResidualFourierCoefficient h := by
  classical
  induction s using Finset.induction_on with
  | empty=>simp
  | @insert i s hi ih=>
    have hpi:=hp i <| Finset.mem_insert_self _ _
    have hpri:=hprimary i <| Finset.mem_insert_self _ _
    have hps :=fun j hj=>hp j <| Finset.mem_insert_of_mem hj
    have hprs :=fun j hj=>hprimary j <| Finset.mem_insert_of_mem hj
    have hcpi :=IsCoprime.prod_right fun j hj=>
      hpair i (Finset.mem_insert_self _ _) j (Finset.mem_insert_of_mem hj) <| by intro he;subst j;exact hi hj
    have hbs :=Finset.prod_ne_zero_iff.mpr fun j hj=>hps j hj |>.ne_zero
    have hpb:¬p i∣h*(∏j∈s,p j):=by
      intro hd
      rcases hpi.dvd_mul.mp hd with hd|hd
      · exact hph i (Finset.mem_insert_self _ _) hd
      · exact hpi.not_isUnit <| hcpi.isUnit_of_dvd hd
    rw [Finset.prod_insert hi,show h*(p i*(∏j∈s,p j))=h*(∏j∈s,p j)*p i by ring,
      sourceResidualFourierCoefficient_prime_normalized (p i) hpi hpri _ hpb,ih hps hprs (fun j hj k hk hjk=>hpair j (Finset.mem_insert_of_mem hj) k (Finset.mem_insert_of_mem hk) hjk)
        fun j hj=>hph j <| Finset.mem_insert_of_mem hj,
      mul_comm (p i) <| ∏j∈s,p j,
      normalizedCubicUnitGauss_coprime_product _ _ hbs hpi.ne_zero
        (primary_finset_product s p hprs) hpri hcpi.symm,
      symbol_mul_denominator,map_mul,
      show (9:Eis)*(h*(∏j∈s,p j))=9*h*(∏j∈s,p j) by ring,
      symbol_mul_numerator _ _ (p i) hpri,map_mul]
    ring

end

lemma symbol_nine_eq_paperLambda (n:Eis) (hn:lambda^2∣n-1) :
    symbol 9 n=symbol ramifiedTraceLambda n := by
  have he:(9:Eis)=ramifiedTraceLambda^4:=by
    rw [show (4:ℕ)=2*2 from rfl,pow_mul,ramifiedTraceLambda_square]
    norm_num
  rw [he,symbol_pow_numerator _ _ hn,show (4:ℕ)=3+1 from rfl,pow_add,
    symbol_cube_of_isCoprime _ _ hn <| ramified_character_coprime 0 1 _ n (Or.inl <| by simp) hn,pow_one,one_mul]

theorem sourceResidualFourierCoefficient_primary_product {ι:Type*}
    (s:Finset ι) (p:ι→Eis) (hp:∀i∈s,Prime (p i))
    (hprimary:∀i∈s,lambda^2∣p i-1)
    (hpair:∀i∈s,∀j∈s,i≠j→IsCoprime (p i) (p j)) :
    star (sourceResidualFourierCoefficient <| ∏i∈s,p i)=
      star (sourceResidualFourierCoefficient 1)*
        star (eisEmbedding <| symbol ramifiedTraceLambda <| ∏i∈s,p i)*
        normalizedCubicUnitGauss (∏i∈s,p i) := by
  have he:=sourceResidualFourierCoefficient_prime_product s p hp hprimary hpair 1
    fun i hi=>fun hd=>hp i hi |>.not_isUnit <| isUnit_of_dvd_one hd
  simp only [one_mul,mul_one] at he
  rw [symbol_nine_eq_paperLambda _ <| primary_finset_product s p hprimary] at he
  rw [he,star_mul,star_mul,star_star]
  ring

end
open CubicJacobiGlobal

theorem sourceArithmeticResidue_primary_cube (b:Eis) (hb:b≠0)
    (hbprimary:lambda^2∣b-1) (h:Eis) (hh:h≠0) :
    sourceArithmeticResidue (h*b^3)=sourceArithmeticResidue h := by
  obtain ⟨s,hs,hpr⟩:=exists_primary_prime_factorization b hb hbprimary
  rw [←hs]
  clear hs hb hbprimary b
  induction s using Multiset.induction_on generalizing h with
  | empty=>simp
  | @cons p s ih=>
    have hp:=hpr p <| Multiset.mem_cons_self _ _
    have hs :=fun q hq=>hpr q <| Multiset.mem_cons_of_mem hq
    have hs0:s.prod≠0:=fun hz => hs 0 (Multiset.prod_eq_zero_iff.mp hz) |>.1.ne_zero rfl
    rw [Multiset.prod_cons,show h*(p*s.prod)^3=h*s.prod^3*p^3 by ring,
      sourceArithmeticResidue_prime_cube p hp.1 hp.2 _ <| mul_ne_zero hh <| pow_ne_zero _ hs0]
    exact ih h hh hs

theorem sourceResidualFourierCoefficient_primary_cube (b:Eis) (hb:b≠0)
    (hbprimary:lambda^2∣b-1) (h:Eis) (hh:h≠0) :
    sourceResidualFourierCoefficient (h*b^3)=
      (‖eisEmbedding b‖:ℂ)*sourceResidualFourierCoefficient h := by
  rw [sourceResidualFourierCoefficient,cubicBesselNormalizer_mul_cube h b hb,
    sourceArithmeticResidue_primary_cube b hb hbprimary h hh,sourceResidualFourierCoefficient]
  ring

end
open scoped MatrixGroups
open CubicJacobiGlobal CompletedGauss

lemma cubicSymbol_prime_zero (p:Eis) (hp:Prime p) (hprimary:lambda^2∣p-1)
    (x:Eis) (hpx:p∣x) : symbol x p=0 := by
  let :=PrincipalIdealRing.isMaximal_of_irreducible hp.irreducible
  rw [symbol_prime p hp hprimary,primeValue_eq _ <| primary_maximal_divisor_good p hprimary _ <| Ideal.subset_span <| by simp,
    Ideal.Quotient.eq_zero_iff_mem.mpr <| Ideal.mem_span_singleton.mpr hpx,MulChar.map_zero]

lemma cubicSymbol_zero_of_not_coprime (n:Eis) (hn:n≠0) (hprimary:lambda^2∣n-1)
    (x:Eis) (hnot:¬IsCoprime n x) : symbol x n=0 := by
  obtain ⟨s,hs,hp⟩:=exists_primary_prime_factorization n hn hprimary
  rw [←hs] at hnot ⊢
  clear hs hn hprimary n
  induction s using Multiset.induction_on with
  | empty=>exact False.elim <| hnot (isCoprime_one_left : IsCoprime (1:Eis) x)
  | @cons p s ih=>
    have hprime:=hp p <| Multiset.mem_cons_self _ _
    have hrest :=fun q hq=>hp q <| Multiset.mem_cons_of_mem hq
    rw [Multiset.prod_cons,symbol_mul_denominator]
    by_cases hc:IsCoprime p x
    · rw [ih (fun h=>hnot <| by simpa using hc.mul_left h) hrest,mul_zero]
    · rw [cubicSymbol_prime_zero p hprime.1 hprime.2 x
        <| hprime.1.irreducible.dvd_iff_not_isCoprime.mpr hc,zero_mul]

lemma cubicRow_eq_idealSymbol (I:EisIdeal) (hI:primaryGenerator I≠0)
    (hsq:Squarefree I) (a:Eis) :
    cubicRow I hI (Ideal.Quotient.mk I a)=eisEmbedding (idealSymbol I a) := by
  rw [cubicRow_mk]
  simp_rw [canonicalSextic_pow_two,MulChar.ringHomComp_apply,←primeValue_eq]
  change (∏P:primeSupport I,eisEmbedding (primeValue P.val a))=eisEmbedding (idealSymbol I a)
  rw [←Finset.prod_subtype (primeSupport I) (fun _=>Iff.rfl)
    fun P=>eisEmbedding <| primeValue P a,←map_prod]
  have hI0:=primaryGenerator_ne_zero_ideal I hI
  congr 1
  rw [idealSymbol,ite_eq_right hI0]
  change ((primeSupport I |>.val.map (primeValue · a)).prod)=_
  have hv:(primeSupport I).val=UniqueFactorizationMonoid.normalizedFactors I:=by
    simpa only [primeSupport, Multiset.toFinset_val] using UniqueFactorizationMonoid.squarefree_iff_nodup_normalizedFactors hI0 |>.mp hsq |>.dedup
  rw [hv]

lemma cubicUnitGaussSum_full (n:Eis) (hn:n≠0) (hprimary:lambda^2∣n-1) (h:Eis) :
    cubicUnitGaussSum h n=
      ∑'x:Eis⧸⟮n⟯,eisEmbedding (symbol (GaussianShiftedPartition.representative n x) n)*
        quotientTrace n hn (Ideal.Quotient.mk _ h*x) := by
  let f :=fun x=>
    eisEmbedding (symbol (GaussianShiftedPartition.representative n x) n)*
      quotientTrace n hn (Ideal.Quotient.mk _ h*x)
  have hsup:Function.support f⊆{x|IsUnit x}:=by
    intro x hx
    by_contra hnot
    change ¬IsUnit x at hnot
    have hcop:¬IsCoprime n (GaussianShiftedPartition.representative n x):=by
      intro hc
      apply hnot
      simpa only [GaussianShiftedPartition.representative_spec] using (isUnit_quotient_span_iff n (GaussianShiftedPartition.representative n x) |>.mpr hc)
    exact hx <| by simp only [f,cubicSymbol_zero_of_not_coprime n hn hprimary _ hcop,map_zero,zero_mul]
  change cubicUnitGaussSum h n=∑'x,f x
  rw [←tsum_subtype_eq_of_support_subset hsup]
  unfold cubicUnitGaussSum
  apply tsum_congr
  intro x
  dsimp only [f]
  rw [←GaussianShiftedPartition.representative_spec n x.val,quotientTrace_mk_product]
  simp only [GaussianShiftedPartition.representative_spec]

theorem normalizedCubicUnitGauss_eq_gaussTwo (I:EisIdeal)
    (hI:primaryGenerator I≠0) (hsq:Squarefree I) :
    normalizedCubicUnitGauss (primaryGenerator I)=gaussTwo I hI := by
  let n:=primaryGenerator I
  let :=finite_quotient_span hI
  let:Fintype <| Eis⧸⟮n⟯:=Fintype.ofFinite _
  let e:=Ideal.quotEquivOfEq (primaryGenerator_spec I hI).1
  rw [normalizedCubicUnitGauss,cubicUnitGaussSum_full _ hI (primaryGenerator_spec I hI).2 1,
    tsum_fintype]
  change (∑x:Eis⧸⟮n⟯,eisEmbedding (symbol (GaussianShiftedPartition.representative n x) n)*
    quotientTrace n hI (Ideal.Quotient.mk _ 1*x))/(‖eisEmbedding n‖:ℂ)=
    (∑x:Eis⧸⟮n⟯,cubicRow I hI (e x)*quotientTrace n hI x)/(‖eisEmbedding n‖:ℂ)
  congr 1
  apply Finset.sum_congr rfl
  intro x hx
  obtain ⟨a,rfl⟩:=Ideal.Quotient.mk_surjective x
  rw [Ideal.quotEquivOfEq_mk,cubicRow_eq_idealSymbol I hI hsq]
  have hc :=
    gaussRep_mk_congr n a
  rw [symbol_congr hc,show symbol a n=idealSymbol I a by
    unfold symbol
    rw [primaryGenerator_spec I hI |>.1],map_one,one_mul]

end
open scoped Topology
open Finset Complex
open scoped Classical
open ActualEisensteinCubic ConcreteTraceCRT
open scoped LSeries.notation ArithmeticFunction.Moebius
open Ideal UniqueFactorizationMonoid
open scoped ContDiff

section
open scoped MatrixGroups

section
open CubicJacobiGlobal CompletedGauss

lemma primaryGenerator_squarefree_support (I:EisIdeal) (hI:primaryGenerator I≠0)
    (hsq:Squarefree I) : primaryGenerator I=∏P∈primeSupport I,primaryPrime P := by
  have hI0:=primaryGenerator_ne_zero_ideal I hI
  have hv:(primeSupport I).val=UniqueFactorizationMonoid.normalizedFactors I:=by
    simpa only [primeSupport, Multiset.toFinset_val] using UniqueFactorizationMonoid.squarefree_iff_nodup_normalizedFactors hI0 |>.mp hsq |>.dedup
  unfold primaryGenerator
  rw [ite_eq_right hI0]
  change _=(primeSupport I |>.val.map primaryPrime).prod
  rw [hv]

lemma primaryPrime_isPrime_of_mem (I P:EisIdeal) (hI:primaryGenerator I≠0)
    (hP:P∈primeSupport I) : Prime <| primaryPrime P := by
  have hp0:=primaryPrime_factor_ne_zero I P hI <| Multiset.mem_toFinset.mp hP
  have hs:=primaryPrime_spec P hp0
  let :=hs.1
  apply Ideal.span_singleton_prime hp0 |>.mp
  rw [hs.2.2.1]
  infer_instance

lemma primaryPrime_support_coprime (I:EisIdeal) (hI:primaryGenerator I≠0)
    (P:EisIdeal) (hP:P∈primeSupport I) (Q:EisIdeal) (hQ:Q∈primeSupport I) (hne:P≠Q) :
    IsCoprime (primaryPrime P) <| primaryPrime Q := by
  have hp:=primaryPrime_spec P <| primaryPrime_factor_ne_zero I P hI <| Multiset.mem_toFinset.mp hP
  have hq:=primaryPrime_spec Q <| primaryPrime_factor_ne_zero I Q hI <| Multiset.mem_toFinset.mp hQ
  let :=hp.1
  let :=hq.1
  apply Ideal.isCoprime_span_singleton_iff _ _ |>.mp
  rw [hp.2.2.1,hq.2.2.1]
  exact Ideal.isCoprime_of_isMaximal hne

def infinityCoefficientScalar : ℂ := star <| sourceResidualFourierCoefficient 1

theorem infinityCoefficient_squarefree (I:EisIdeal) (hI:primaryGenerator I≠0)
    (hsq:Squarefree I) :
    star (sourceResidualFourierCoefficient <| primaryGenerator I)=
      infinityCoefficientScalar*
        star (eisEmbedding <| symbol ramifiedTraceLambda <| primaryGenerator I)*gaussTwo I hI := by
  have he:=sourceResidualFourierCoefficient_primary_product (primeSupport I) primaryPrime
    (fun P hP=>primaryPrime_isPrime_of_mem I P hI hP) (by
      intro P hP
      exact primaryPrime_spec P (primaryPrime_factor_ne_zero I P hI <| Multiset.mem_toFinset.mp hP) |>.2.2.2)
    <| primaryPrime_support_coprime I hI
  rw [←primaryGenerator_squarefree_support I hI hsq,normalizedCubicUnitGauss_eq_gaussTwo I hI hsq] at he
  exact he

theorem infinityCoefficient_squarefree_cube (I J:EisIdeal)
    (hI:primaryGenerator I≠0) (hJ:primaryGenerator J≠0) (hsq:Squarefree I) :
    star (sourceResidualFourierCoefficient <| primaryGenerator I*primaryGenerator J^3)=
      infinityCoefficientScalar*(‖eisEmbedding <| primaryGenerator J‖:ℂ)*
        star (eisEmbedding <| symbol ramifiedTraceLambda <| primaryGenerator I)*gaussTwo I hI := by
  rw [sourceResidualFourierCoefficient_primary_cube _ hJ (primaryGenerator_spec J hJ).2 _ hI,
    star_mul,infinityCoefficient_squarefree I hI hsq]
  simp only [Complex.star_def,Complex.conj_ofReal]
  ring

end
open CubicJacobiGlobal CompletedGauss

theorem sourceArithmeticResidue_valuation_ne_two (I P:EisIdeal)
    (hI:primaryGenerator I≠0) (hP:P∈normalizedFactors I)
    (hS:sourceArithmeticResidue (primaryGenerator I)≠0) :
    (normalizedFactors I).count P%3≠2 := by
  have hI0:=primaryGenerator_ne_zero_ideal I hI
  have hprime:=prime_of_normalized_factor P hP
  let p:=primaryPrime P
  have hp0 :=primaryPrime_factor_ne_zero I P hI hP
  have hps:=primaryPrime_spec P hp0
  have hp :=primaryPrime_isPrime_of_mem I P hI <| Multiset.mem_toFinset.mpr hP
  obtain ⟨J,hJ,hnot⟩:=FiniteMultiplicity.of_prime_left hprime hI0 |>.exists_eq_pow_mul_and_not_dvd
  have hgen:primaryGenerator I=p^multiplicity P I*primaryGenerator J:=Eq.trans (congrArg primaryGenerator hJ) <| by
        rw [primaryGenerator_mul,primaryGenerator_pow]
        rw [show primaryGenerator P=p by
          rw [←hps.2.2.1,primaryGenerator_span p hp0 hps.2.2.2]]
  have hgJ:primaryGenerator J≠0:=fun hz => hI <| by rw [hgen,hz,mul_zero]
  have hpd:¬p∣primaryGenerator J:=by
    intro hd
    apply hnot
    rw [Ideal.dvd_iff_le,←hps.2.2.1,←primaryGenerator_spec J hgJ |>.1,
      Ideal.span_singleton_le_span_singleton]
    exact hd
  have hcount:=multiplicity_eq_count_normalizedFactors hprime.irreducible hI0
  rw [normalize_normalized_factor P hP] at hcount
  intro hc
  have hm:multiplicity P I%3=2:=by rwa [hcount]
  apply hS
  rw [hgen,mul_comm,sourceArithmeticResidue_prime_power_table p hp hps.2.2.2 _ hpd,
    hm]
  norm_num

section
variable (I:EisIdeal)

def thetaSquarefreePart : EisIdeal :=
  ∏P∈primeSupport I |>.filter fun P=>(normalizedFactors I).count P%3=1,P

def thetaCubePart : EisIdeal :=
  ∏P∈primeSupport I,P^((normalizedFactors I).count P/3)

lemma thetaSquarefreePart_squarefree : Squarefree <| thetaSquarefreePart I := by
  apply IdealMobiusDivisorSum.squarefree_support_product
  exact Finset.filter_subset _ _

lemma thetaParts_mul_cube (hI:I≠0)
    (he:∀P∈normalizedFactors I,(normalizedFactors I).count P%3≠2) :
    thetaSquarefreePart I*thetaCubePart I^3=I := by
  rw [thetaSquarefreePart,Finset.prod_filter,thetaCubePart,←Finset.prod_pow,←Finset.prod_mul_distrib]
  calc
    _ = (normalizedFactors I).prod :=
      Eq.trans (by
      apply Finset.prod_congr rfl
      intro P hP
      have hp:=he P <| Multiset.mem_toFinset.mp hP
      have hm:(normalizedFactors I).count P%3=0 ∨ (normalizedFactors I).count P%3=1:=by omega
      rcases hm with hm|hm
      · rw [ite_eq_right <| by omega,one_mul,←pow_mul]
        congr 1
        omega
      · rw [ite_eq_left hm,←pow_mul,←pow_succ']
        congr 1
        omega) (Finset.prod_multiset_count <| normalizedFactors I).symm
    _=I:=Ideal.prod_normalizedFactors_eq_self hI

theorem sourceArithmeticResidue_squarefree_cube_support
    (hI:primaryGenerator I≠0) (hS:sourceArithmeticResidue (primaryGenerator I)≠0) :
    Squarefree (thetaSquarefreePart I) ∧
    primaryGenerator (thetaSquarefreePart I)≠0 ∧
    primaryGenerator (thetaCubePart I)≠0 ∧
    thetaSquarefreePart I*thetaCubePart I^3=I := by
  have he:=thetaParts_mul_cube I (primaryGenerator_ne_zero_ideal I hI)
    fun P hP=>sourceArithmeticResidue_valuation_ne_two I P hI hP hS
  have hgen:primaryGenerator I=
      primaryGenerator (thetaSquarefreePart I)*(primaryGenerator <| thetaCubePart I)^3:=Eq.trans (congrArg primaryGenerator he.symm) <| by rw [primaryGenerator_mul,primaryGenerator_pow]
  have hA:primaryGenerator (thetaSquarefreePart I)≠0:=fun hz => hI <| by rw [hgen,hz,zero_mul]
  have hB:primaryGenerator (thetaCubePart I)≠0:=fun hz => hI <| by grind
  exact ⟨thetaSquarefreePart_squarefree I,hA,hB,he⟩

theorem sourceFourier_squarefree_cube_support
    (hI:primaryGenerator I≠0) (hS:sourceResidualFourierCoefficient (primaryGenerator I)≠0) :
    ∃A B:EisIdeal,Squarefree A ∧ primaryGenerator A≠0 ∧ primaryGenerator B≠0 ∧ A*B^3=I := by
  exact ⟨thetaSquarefreePart I,thetaCubePart I,
    sourceArithmeticResidue_squarefree_cube_support I hI <| by
      intro hz
      exact hS <| by rw [sourceResidualFourierCoefficient,hz,mul_zero]⟩

end

theorem sourceFourier_primary_zero_of_base_zero (hC:infinityCoefficientScalar=0)
    (n:Eis) (hprimary:lambda^2∣n-1) : sourceResidualFourierCoefficient n=0 := by
  have hn :=primary_ne_zero n hprimary
  let I:EisIdeal:=⟮n⟯
  have hgen:primaryGenerator I=n:=primaryGenerator_span n hn hprimary
  have hI:primaryGenerator I≠0:=by rwa [hgen]
  by_contra hT
  have hTI:sourceResidualFourierCoefficient (primaryGenerator I)≠0:=by rwa [hgen]
  obtain ⟨A,B,hA,hAg,hBg,hAB⟩:=sourceFourier_squarefree_cube_support I hI hTI
  have harg:primaryGenerator A*primaryGenerator B^3=n:=by
    have he:=congrArg primaryGenerator hAB
    simpa only [primaryGenerator_mul,primaryGenerator_pow,hgen] using he
  have he:=infinityCoefficient_squarefree_cube A B hAg hBg hA
  rw [harg,hC,zero_mul,zero_mul,zero_mul] at he
  exact hT <| star_eq_zero.mp he

end

section
open CubicJacobiGlobal

lemma unramifiedGaussResidue_eq_of_initial_eq (h k:Eis)
    (he:∀s:ℂ,4<s.re→0<s.im→
      unramifiedCubicGaussSeries s h=unramifiedCubicGaussSeries s k) :
    unramifiedGaussResidue h=unramifiedGaussResidue k := by
  have hh:=unramifiedGaussResidue_of_initial_relation h k 0 (fun _=>1) (fun _=>0)
    (fun _ _=>analyticAt_const) (fun _ _=>analyticAt_const)
    continuousAt_const continuousAt_const fun s hs hi=>by simpa using he s hs hi
  simpa using hh

variable (h:Eis)

theorem unramifiedGaussResidue_neg :
    unramifiedGaussResidue (-h)=unramifiedGaussResidue h :=
  unramifiedGaussResidue_eq_of_initial_eq _ _ fun s _ _=>unramifiedCubicGaussSeries_neg s h

theorem unramifiedGaussResidue_lambda_pow (n:ℕ) :
    unramifiedGaussResidue (h*lambda^n)=
      unramifiedGaussResidue (h*lambda^(n%3)) :=
  unramifiedGaussResidue_eq_of_initial_eq _ _ fun s _ _=>unramifiedCubicGaussSeries_lambda_pow s h n

theorem unramifiedGaussResidue_nine_family (u:Eisˣ) (n:ℕ) :
    ∃j k:Fin 3,unramifiedGaussResidue (h*(9*((u:Eis)*lambda^n)))=
      unramifiedGaussResidue (h*omega^j.val*lambda^k.val) := by
  obtain ⟨j,k,hjk⟩:=unramifiedCubicGaussSeries_nine_family h u n
  exact ⟨j,k,unramifiedGaussResidue_eq_of_initial_eq _ _ fun s _ _=>hjk s⟩

end

section

section
open CubicJacobiGlobal

local instance : Fintype Eisˣ := @Fintype.ofFinite _ PrimaryIdealUnitReindex.finite_units

section
variable (h:Eis)

def ramifiedResidueFamilyMass : ℝ :=
  ∑a:Fin 3×Fin 3,‖unramifiedGaussResidue <| h*omega^a.1.val*lambda^a.2.val‖

lemma ramifiedResidueFamilyMass_nonneg : 0≤ramifiedResidueFamilyMass h :=
  Finset.sum_nonneg fun _ _=>norm_nonneg _

lemma unramifiedGaussResidue_family_norm_le (j k:Fin 3) :
    ‖unramifiedGaussResidue <| h*omega^j.val*lambda^k.val‖≤ramifiedResidueFamilyMass h := by
  unfold ramifiedResidueFamilyMass
  exact Finset.single_le_sum (a:=(j,k)) (s:=Finset.univ)
    (f:=fun a:Fin 3×Fin 3=>‖unramifiedGaussResidue <| h*omega^a.1.val*lambda^a.2.val‖)
    (fun _ _=>norm_nonneg _) <| Finset.mem_univ (j,k)

lemma unramifiedGaussResidue_nine_norm_le (u:Eisˣ) (n:ℕ) :
    ‖unramifiedGaussResidue <| h*(9*((u:Eis)*lambda^n))‖≤ramifiedResidueFamilyMass h := by
  obtain ⟨j,k,hjk⟩:=unramifiedGaussResidue_nine_family h u n
  rw [hjk]
  exact unramifiedGaussResidue_family_norm_le h j k

end

section
variable (u:Eisˣ) (n:ℕ)

theorem unramifiedGaussResidue_unit_lambda_family :
    ∃j k:Fin 3,unramifiedGaussResidue ((u:Eis)*lambda^n)=
      unramifiedGaussResidue (omega^j.val*lambda^k.val) := by
  obtain ⟨j,hj⟩:=unit_eq_sign_omega u
  refine ⟨j,⟨n%3,Nat.mod_lt _ <| by decide⟩,?_⟩
  rcases hj with hj|hj
  · rw [hj,unramifiedGaussResidue_lambda_pow]
  · rw [hj,neg_mul,unramifiedGaussResidue_neg,unramifiedGaussResidue_lambda_pow]

lemma unramifiedGaussResidue_unit_lambda_norm_le :
    ‖unramifiedGaussResidue <| (u:Eis)*lambda^n‖≤ramifiedResidueFamilyMass 1 := by
  obtain ⟨j,k,hjk⟩:=unramifiedGaussResidue_unit_lambda_family u n
  rw [hjk]
  simpa using unramifiedGaussResidue_family_norm_le 1 j k

lemma ramifiedResidueFamilyMass_unit_lambda_le :
    ramifiedResidueFamilyMass ((u:Eis)*lambda^n)≤9*ramifiedResidueFamilyMass 1 := by
  calc
    _≤∑a:Fin 3×Fin 3,ramifiedResidueFamilyMass 1:=by
      apply Finset.sum_le_sum
      intro a ha
      let v :=u*ramifiedOmegaUnit^a.1.val
      have he:(u:Eis)*lambda^n*omega^a.1.val*lambda^a.2.val=
          (v:Eis)*lambda^(n+a.2.val):=by
        simp only [v,Units.val_mul,Units.val_pow_eq_pow_val,ramifiedOmegaUnit_val,pow_add]
        ring
      rw [he]
      exact unramifiedGaussResidue_unit_lambda_norm_le v _
    _=_:=by simp

end

theorem sourceArithmeticResidue_family_bound (h:Eis) (hh:h≠0) :
    ‖sourceArithmeticResidue h‖≤
      ((∑i:PrincipalRamifiedIndex h,‖principalRamifiedWeight h i <| 4/3‖)+3)*
        ramifiedResidueFamilyMass h/(4*(9*Real.sqrt 3/2)) := by
  have hM:=ramifiedResidueFamilyMass_nonneg h
  have hden:0<4*(9*Real.sqrt 3/2):=by positivity
  rw [sourceArithmeticResidue_eq_ramified_table h hh]
  split_ifs with hphase
  · rw [norm_div,norm_mul,Complex.norm_ofNat,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos <| show 0<(9*Real.sqrt 3/2:ℝ) by positivity]
    apply div_le_div_of_nonneg_right _ hden.le
    calc
      _ ≤ (∑i:PrincipalRamifiedIndex h,‖principalRamifiedWeight h i <| 4/3‖)*
          ramifiedResidueFamilyMass h+3*ramifiedResidueFamilyMass h :=
        le_trans (norm_add_le _ _) (by
        apply add_le_add
        · calc
            _ ≤ ∑i:PrincipalRamifiedIndex h,‖principalRamifiedWeight h i <| 4/3‖*
                ramifiedResidueFamilyMass h :=
              le_trans (norm_sum_le _ _) <| by
              apply Finset.sum_le_sum
              intro i hi
              rw [norm_mul]
              exact mul_le_mul_of_nonneg_left
                (unramifiedGaussResidue_nine_norm_le h i.1 <| i.2.val+2) <| norm_nonneg _
            _=_:=by rw [Finset.sum_mul]
        · rw [norm_mul,Complex.norm_ofNat]
          have hb:=unramifiedGaussResidue_nine_norm_le h (1:Eisˣ) 0
          simp only [Units.val_one,pow_zero,mul_one] at hb
          simpa only [mul_comm 9 h] using mul_le_mul_of_nonneg_left hb (by norm_num : (0:ℝ)≤3))
      _=_:=by ring
  · rw [norm_zero]
    positivity

end

section
open CubicJacobiGlobal

local instance : Fintype Eisˣ := @Fintype.ofFinite _ PrimaryIdealUnitReindex.finite_units
def ramifiedDecayRatio : ℝ := (3:ℝ)^(-(1/3:ℝ))

lemma ramifiedDecayRatio_pos : 0<ramifiedDecayRatio :=
  Real.rpow_pos_of_pos (by norm_num) _

lemma ramifiedDecayRatio_lt_one : ramifiedDecayRatio<1 :=
  Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) <| by norm_num

lemma explicitRamifiedCoefficient_norm_le (h:Eis) (u:Eisˣ) (n:ℕ) :
    ‖explicitRamifiedCoefficient h u n‖≤(3^n:ℕ) := by
  unfold explicitRamifiedCoefficient
  split_ifs with hd
  · dsimp only
    split_ifs <;> simp [residueAdditive,breveE_norm]
  · simp

lemma ramifiedWeight_norm_scalar (n:ℕ) :
    ‖((3^n:ℕ):ℂ)^(-(4/3:ℂ))‖*(3^n:ℕ)=ramifiedDecayRatio^n := by
  have ha:0<(3:ℝ)^n:=pow_pos (by norm_num) _
  have hn:‖((3:ℂ)^n)^(-(4/3:ℂ))‖=((3:ℝ)^n)^(-(4/3:ℝ)):=by
    have he:=Complex.norm_cpow_eq_rpow_re_of_pos ha <| -(4/3:ℂ)
    rw [show (-(4/3:ℂ)).re=-(4/3:ℝ) by norm_num] at he
    simpa only [Complex.ofReal_pow,Complex.ofReal_ofNat] using he
  simp only [Nat.cast_pow,Nat.cast_ofNat]
  rw [hn]
  calc
    _=
        ((3:ℝ)^n)^(-(4/3:ℝ))*((3:ℝ)^n) ^ᵣ 1:=by rw [Real.rpow_one]
    _=((3:ℝ)^n)^(-(1/3:ℝ)):=by
      rw [←Real.rpow_add ha]
      congr 1
      norm_num
    _=_:=Real.rpow_natCast_mul (by norm_num) n _ |>.symm
    _=(3:ℝ)^((-(1/3:ℝ))*(n:ℝ)):=by rw [mul_comm]
    _=_:=by
      rw [Real.rpow_mul <| by norm_num,Real.rpow_natCast]
      rfl

lemma principalRamifiedWeight_norm_le (h:Eis) (i:PrincipalRamifiedIndex h) :
    ‖principalRamifiedWeight h i <| 4/3‖≤ramifiedDecayRatio^(i.2.val+2) := by
  unfold principalRamifiedWeight
  rw [norm_mul]
  exact le_of_le_of_eq (mul_le_mul_of_nonneg_left (explicitRamifiedCoefficient_norm_le h i.1 _) <| norm_nonneg _)
    <| ramifiedWeight_norm_scalar _

theorem principalRamifiedWeight_sum_norm_le (h:Eis) :
    (∑i:PrincipalRamifiedIndex h,‖principalRamifiedWeight h i <| 4/3‖)≤
      6*ramifiedDecayRatio^2/(1-ramifiedDecayRatio) := by
  have ht0:=ramifiedDecayRatio_pos.le
  have ht1:=ramifiedDecayRatio_lt_one
  have hfin:(∑n:Fin (ramifiedFrequencyBound h+1),ramifiedDecayRatio^(n.val+2))≤
      ramifiedDecayRatio^2/(1-ramifiedDecayRatio):=by
    rw [Fin.sum_univ_eq_sum_range fun n =>ramifiedDecayRatio^(n+2)]
    simp_rw [pow_add,mul_comm _ <| ramifiedDecayRatio^2]
    rw [←Finset.mul_sum]
    simpa only [div_eq_mul_inv] using mul_le_mul_of_nonneg_left (by
      rw [←tsum_geometric_of_lt_one ht0 ht1]
      exact summable_geometric_of_lt_one ht0 ht1 |>.sum_le_tsum _ fun n _=>pow_nonneg ht0 n) <| sq_nonneg ramifiedDecayRatio
  calc
    _≤_:=
      Finset.sum_le_sum fun i _=>principalRamifiedWeight_norm_le h i
    _ ≤ 6*(ramifiedDecayRatio^2/(1-ramifiedDecayRatio)) :=
      le_of_eq_of_le (by
      rw [Fintype.sum_prod_type]
      simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
      rw [show Fintype.card Eisˣ=6 by
        simpa only [Nat.card_eq_fintype_card] using PrimaryIdealUnitReindex.card_units_eq_six]
      norm_num) <| mul_le_mul_of_nonneg_left hfin <| by norm_num
    _=_:=by ring

end
open CubicJacobiGlobal

local instance : Fintype Eisˣ := @Fintype.ofFinite _ PrimaryIdealUnitReindex.finite_units

def ramifiedSourceFamilyConstant : ℝ :=
  (6*ramifiedDecayRatio^2/(1-ramifiedDecayRatio)+3)/(4*(9*Real.sqrt 3/2))

lemma ramifiedSourceFamilyConstant_nonneg : 0≤ramifiedSourceFamilyConstant := by
  have ht :=sub_pos.mpr ramifiedDecayRatio_lt_one
  unfold ramifiedSourceFamilyConstant
  positivity

theorem sourceArithmeticResidue_nine_family_bound (h:Eis) (hh:h≠0) :
    ‖sourceArithmeticResidue h‖≤ramifiedSourceFamilyConstant*ramifiedResidueFamilyMass h := by
  have hm:=ramifiedResidueFamilyMass_nonneg h
  refine sourceArithmeticResidue_family_bound h hh |>.trans ?_
  have hw:(∑i:PrincipalRamifiedIndex h,‖principalRamifiedWeight h i <| 4/3‖)+3≤
      6*ramifiedDecayRatio^2/(1-ramifiedDecayRatio)+3:=by
    linarith [principalRamifiedWeight_sum_norm_le h]
  calc
    _≤_:=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hw hm) <| by positivity
    _=ramifiedSourceFamilyConstant*ramifiedResidueFamilyMass h:=by
      unfold ramifiedSourceFamilyConstant
      ring

theorem sourceArithmeticResidue_unit_lambda_bound (u:Eisˣ) (n:ℕ) :
    ‖sourceArithmeticResidue <| (u:Eis)*lambda^n‖≤
      9*ramifiedSourceFamilyConstant*ramifiedResidueFamilyMass 1 := by
  refine sourceArithmeticResidue_nine_family_bound _ (ramifiedElement_ne_zero u n) |>.trans ?_
  convert (mul_le_mul_of_nonneg_left (ramifiedResidueFamilyMass_unit_lambda_le u n)
    ramifiedSourceFamilyConstant_nonneg) using 1 ; ring

end
open scoped MatrixGroups
open CubicKubota CubicJacobiGlobal

def extraPeriodWitness : levelThree := by
  let M:SL(2,Eis):=⟨!![1+3*omega,3*omega^2;-3,1-3*omega],by
    rw [Matrix.det_fin_two_of]
    ring⟩
  refine ⟨M,levelThree_of_entries M ?_⟩
  intro i j
  fin_cases i <;> fin_cases j
  · exact ⟨omega,by change 1+3*omega-1=3*omega;ring⟩
  · exact ⟨omega^2,by change 3*omega^2-0=3*omega^2;ring⟩
  · exact ⟨-1,by change -3-(0:Eis)=3*(-1);ring⟩
  · exact ⟨-omega,by change 1-3*omega-1=3*(-omega);ring⟩

def rationalLowerMinusThree : SL(2,ℤ):=⟨!![1,0;-3,1],by simp [Matrix.det_fin_two]⟩

lemma extraPeriodWitness_factor :
    integralComplexMatrix (extraPeriodWitness:SL(2,Eis))=
      complexTranslation (-eisEmbedding omega)*
        integralComplexMatrix (rationalEmbedding rationalLowerMinusThree)*
        complexTranslation (eisEmbedding omega) := by
  apply Subtype.ext
  simp only [Matrix.SpecialLinearGroup.coe_mul]
  apply Matrix.ext
  intro i j
  simp only [Matrix.mul_apply, Fin.sum_univ_two, integralComplexMatrix_apply,
    rationalEmbedding, Matrix.SpecialLinearGroup.map_apply_coe]
  fin_cases i <;> fin_cases j <;>
    simp [extraPeriodWitness, rationalLowerMinusThree, complexTranslation, map_ofNat] <;> ring

lemma extraPeriodWitness_character : complexCharacter extraPeriodWitness=eisEmbedding omega := by
  change eisEmbedding (symbol (-3) <| 1+3*omega)=eisEmbedding omega
  apply congrArg eisEmbedding
  rw [symbol_neg_numerator _ _ <| lambda_sq_dvd_three.trans ⟨omega,by ring⟩]
  have he:=ramified_symbol_at_omega (-(ramifiedOmegaUnit^2)) 2 2
    <| Or.inr rfl
  have hnum:((-(ramifiedOmegaUnit^2):Eisˣ):Eis)*lambda^2=3:=by
    simp only [Units.val_neg,Units.val_pow_eq_pow_val,ramifiedOmegaUnit_val]
    rw [show lambda^2=-3*omega by
      change (omega-1)^2=-3*omega
      linear_combination ramified_omega_relation]
    trans 3*omega^3
    · ring
    · rw [omega_primitive.pow_eq_one];ring
  rw [hnum] at he
  exact he.trans <| by
    norm_num only [Nat.reduceMul]
    calc
      omega^4=omega^3*omega:=by ring
      _=omega:=by rw [omega_primitive.pow_eq_one,one_mul]

lemma extraPeriodWitness_character_ne_one : complexCharacter extraPeriodWitness≠1 := by
  rw [extraPeriodWitness_character]
  intro he
  exact omega_primitive.ne_one (by decide) <| eisEmbedding_injective <| by simpa using he

theorem cubicSource_not_eisenstein_periodic :
    ¬(∀a:Eis,∀w:HyperbolicSpace,
      cubicSourceResidualFunction (complexTranslation (eisEmbedding a) • w)=
        cubicSourceResidualFunction w) := by
  intro hperiod
  apply cubicSourceResidualFunction_ne_zero
  funext w
  have hneg (u:HyperbolicSpace):
      cubicSourceResidualFunction (complexTranslation (-eisEmbedding omega) • u)=
        cubicSourceResidualFunction u:=by
    simpa only [map_neg] using hperiod (-omega) u
  have hinv:cubicSourceResidualFunction
      (integralComplexMatrix (extraPeriodWitness:SL(2,Eis)) • w)=cubicSourceResidualFunction w:=by
    rw [extraPeriodWitness_factor,mul_smul,mul_smul,hneg,
      cubicSourceResidualFunction_rational_invariant,hperiod]
  have hchar:=cubicSourceResidualFunction_automorphy (sourceLevelInclusion extraPeriodWitness) w
  change cubicSourceResidualFunction (integralComplexMatrix (extraPeriodWitness:SL(2,Eis)) • w)=
    levelTwoComplexCharacter ⟨(extraPeriodWitness:SL(2,Eis)),levelThree_le_levelTwo extraPeriodWitness.property⟩*
      cubicSourceResidualFunction w at hchar
  rw [levelTwoComplexCharacter_restrict] at hchar
  rw [hinv] at hchar
  exact mul_eq_zero.mp (by
    linear_combination -hchar) |>.resolve_left <| sub_ne_zero.mpr extraPeriodWitness_character_ne_one

end OAI.CubicEisenstein
