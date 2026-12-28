module

public import OAI.NumberTheory.DirichletL.Reciprocity.PrimaryCongruences

@[expose] public noncomputable section

namespace OAI

open MulChar AddChar Filter MeasureTheory Finset ActualEisensteinCubic ShortDraftLatticeCount ConcreteTraceCRT Ideal NumberField RingOfIntegers Set

open scoped Classical

namespace CubicEisenstein

namespace SubexponentialBesselCoefficients

variable (coeff : SubexponentialBesselCoefficients) (a : ℝ) (ha : 0<a)
include ha

theorem series_cusp_decay :
    ∃C,0≤C ∧ ∀v z,a≤v → ‖coeff.series (v,z)‖≤C*Real.exp (-residualCuspDecayRate*v) := by
  obtain ⟨D,hD,hterm⟩ := coeff.term_cusp_bound a ha
  let S : ℝ := ∑'h : ActualEisensteinCubic.O,Real.exp (-(Real.pi*a/2)*‖cuspFrequency h‖)
  refine ⟨D*S*(2/(2*residualCuspDecayRate)),by have := residualCuspDecayRate_pos;positivity,?_⟩
  intro v z hav
  have hv : 0<v := ha.trans_le hav
  have hb (h : ActualEisensteinCubic.O) : ‖coeff.term h (v,z)‖≤
      D*v*Real.exp (-(2*residualCuspDecayRate)*v) *Real.exp (-(Real.pi*a/2)*‖cuspFrequency h‖) := by
    by_cases hh : h=0
    · simp only [term,ite_eq_left hh,norm_zero]
      positivity
    exact (hterm h v z hav).trans ((mul_le_mul_of_nonneg_left (show Real.exp (-(Real.pi*v)*‖cuspFrequency h‖)≤ Real.exp (-(2*residualCuspDecayRate)*v)*Real.exp (-(Real.pi*a/2)*‖cuspFrequency h‖) by
        rw [←Real.exp_add]
        apply Real.exp_le_exp.mpr
        unfold residualCuspDecayRate
        nlinarith [mul_le_mul_of_nonneg_left (cuspFrequency_norm_lower h hh) (show 0≤Real.pi*v/2 by positivity), mul_le_mul_of_nonneg_left hav (show 0≤Real.pi*‖cuspFrequency h‖/2 by positivity)]) (by positivity)).trans_eq (by ring))
  calc
    _ ≤ _ := tsum_of_norm_bounded ((summable_exp_neg_cuspFrequency_norm (Real.pi*a/2) (by positivity)).hasSum.mul_left (D*v*Real.exp (-(2*residualCuspDecayRate)*v))) hb
    _ = D*S *(v*Real.exp (-(2*residualCuspDecayRate)*v)) := by ring
    _ ≤ _ :=
      mul_le_mul_of_nonneg_left (norm_mul_exp_neg_bound (2*residualCuspDecayRate) v
        (mul_pos (by norm_num) residualCuspDecayRate_pos)) (mul_nonneg hD (by positivity))
    _ = _ := by
      grind

theorem series_cubic_decay :
    ∃C,0≤C ∧ ∀v z,a≤v → ‖coeff.series (v,z)‖≤C/v^3 := by
  obtain ⟨C,hC,hbound⟩ := coeff.series_cusp_decay a ha
  let k := residualCuspDecayRate
  have hk := residualCuspDecayRate_pos
  refine ⟨C*(6/k^3),by positivity,?_⟩
  intro v z hav
  have hv := ha.trans_le hav
  apply (le_div_iff₀ (pow_pos hv 3)).mpr
  calc
    _ ≤ _ := mul_le_mul_of_nonneg_right (hbound v z hav) (pow_nonneg hv.le 3)
    _ = C*(Real.exp (-k*v)*v^3) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (show Real.exp (-k*v)*v^3≤6/k^3 by
        have hb := Real.pow_div_factorial_le_exp (k*v) (mul_nonneg hk.le hv.le) 3
        have hm := mul_le_mul_of_nonneg_right hb (Real.exp_pos (-k*v)).le
        rw [←Real.exp_add,show k*v+ -k*v=0 by ring,Real.exp_zero] at hm
        apply (le_div_iff₀ (pow_pos hk 3)).mpr
        nlinarith) hC

theorem fullFunction_zero_cubic_decay :
    ∃C,0≤C ∧ ∀v hv z,a≤v →
      ‖coeff.fullFunction 0 (upperPoint z v hv)‖≤C/v^3 := by
  obtain ⟨C,hC,hbound⟩ := coeff.series_cubic_decay a ha
  refine ⟨C,hC,fun v hv z hav => ?_⟩
  simpa only [fullFunction,zero_mul,zero_add,function,hyperbolicHeight_upperPoint,hyperbolicHorizontal_upperPoint]
    using hbound v z hav

end SubexponentialBesselCoefficients

open scoped MatrixGroups

section

open CompletedGauss

open PrimaryIdealUnitReindex (GoodElement)

local notation "ramLambda" => (omega-1:Eis)

lemma halfPrimary_lambda_dvd_three : ramLambda ∣ 3 := (dvd_pow_self ramLambda (by decide)).trans lambda_sq_dvd_three

lemma halfPrimary_lambda_not_dvd_one : ¬ramLambda ∣ 1 := by
  intro h
  exact PrimaryIdealUnitReindex.lambda_prime_actual.not_isUnit (isUnit_of_dvd_one h)

section
variable (j : ℕ)

lemma halfPrimary_omega_pow : ramLambda ∣ omega^j-1 := by
  simpa  using sub_dvd_pow_sub_pow omega 1 j

lemma halfPrimary_not_negative : ¬ramLambda ∣ - omega^j -1 := by
  intro h
  apply halfPrimary_lambda_not_dvd_one
  convert dvd_sub halfPrimary_lambda_dvd_three (show ramLambda ∣ (2:Eis) by
      have hh:=dvd_add h (halfPrimary_omega_pow j)
      convert dvd_neg.mpr hh using 1
      ring) using 1 ;ring

end

abbrev HalfPrimary := {b:Eis // ramLambda ∣ b-1}

lemma halfPrimary_not_dvd (b:HalfPrimary) : ¬ramLambda∣b.val := by
  intro h
  apply halfPrimary_lambda_not_dvd_one
  convert dvd_sub h b.2 using 1 ;ring

def halfPrimaryFromAssociate (p:Fin 3×PrimaryLower) : HalfPrimary :=
  ⟨omega^p.1.val*p.2.val,by
    have ha:ramLambda∣p.2.val-1:=halfPrimary_lambda_dvd_three.trans p.2.2
    convert dvd_add ((halfPrimary_omega_pow p.1.val).mul_right p.2.val) ha using 1 ;ring⟩

lemma halfPrimaryFromAssociate_injective : Function.Injective halfPrimaryFromAssociate := by
  intro p q hpq
  have he:omega^p.1.val*p.2.val=omega^q.1.val*q.2.val:=congrArg Subtype.val hpq
  have hunit (j:Fin 3):IsUnit (omega^j.val):=(omega_primitive.isUnit (by decide)).pow _
  have hab:p.2=q.2:=by
    apply Subtype.ext
    have hg:=congrArg primaryGenerator (by
        simpa only [Ideal.span_singleton_mul_left_unit (hunit p.1),
          Ideal.span_singleton_mul_left_unit (hunit q.1)] using
          congrArg (fun z=>(Ideal.span {z}:Ideal Eis)) he)
    simpa only [primaryGenerator_span p.2.val (primaryLower_ne_zero p.2) (primaryLower_primary p.2),
      primaryGenerator_span q.2.val (primaryLower_ne_zero q.2) (primaryLower_primary q.2)] using hg
  have hj:p.1=q.1:=by
    apply Fin.ext
    apply omega_primitive.pow_inj p.1.isLt q.1.isLt
    rw [hab] at he
    exact mul_right_cancel₀ (primaryLower_ne_zero q.2) he
  grind

def halfPrimaryAssociateEquiv : Fin 3×PrimaryLower ≃ HalfPrimary :=
  Equiv.ofBijective halfPrimaryFromAssociate
    ⟨halfPrimaryFromAssociate_injective,by
        intro b
        let z:GoodElement:=⟨b.val,PrimaryIdealUnitReindex.primaryGenerator_span_ne_zero_iff b.val |>.mpr
          (halfPrimary_not_dvd b)⟩
        let p:=PrimaryIdealUnitReindex.unitIdealEquiv.symm z
        have he:(p.1:Eis)*primaryGenerator p.2.val=b.val:=
          congrArg Subtype.val (PrimaryIdealUnitReindex.unitIdealEquiv.apply_symm_apply z)
        let a:PrimaryLower:=primaryLowerIdealEquiv.symm p.2
        have ha:a.val=primaryGenerator p.2.val:=rfl
        have hea:(p.1:Eis)*a.val=b.val:=by grind
        have hu:ramLambda∣(p.1:Eis)-1:=by
          have hpa:ramLambda∣a.val-1:=halfPrimary_lambda_dvd_three.trans a.2
          have hh:=dvd_sub b.2 (hpa.mul_left (p.1:Eis))
          grind
        obtain ⟨j,hj|hj⟩:=unit_eq_sign_omega p.1
        · exact ⟨(j,a),Subtype.ext (by simpa only [halfPrimaryFromAssociate,hj] using hea)⟩
        grind [halfPrimary_not_negative]⟩

end

def unitCuspUpper (b : Eis) : SL(2,Eis) := ⟨!![1,b;0,1],by simp⟩

def unitCuspDiagonal (u : Eisˣ) : SL(2,Eis) := ⟨!![(u:Eis),0;0,(↑u⁻¹:Eis)],by
  simp⟩

lemma unitCuspUpper_section (b) (z) (v) (hv : 0<v) :
    integralComplexMatrix (unitCuspUpper b)*upperSection z v hv=
      upperSection (z+eisEmbedding b) v hv := by
  apply Subtype.ext
  change (!![1, b; 0, 1] : Matrix (Fin 2) (Fin 2) Eis).map eisEmbedding *
    !![(Real.sqrt v : ℂ), z / Real.sqrt v; 0, (Real.sqrt v)⁻¹] =
    !![(Real.sqrt v : ℂ), (z + eisEmbedding b) / Real.sqrt v;
      0, (Real.sqrt v)⁻¹]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  ring

end CubicEisenstein

open scoped MatrixGroups

namespace CubicEisenstein

section

open CubicKubota

abbrev CubeResidueStrata (p) := Σj:Fin 4,CubicUnitResidue (p^(3-j.val))

def cubeResidueStratumMap (p) (x:CubeResidueStrata p) : Eis⧸Ideal.span {p^3} :=
  Ideal.Quotient.mk _ (p^x.1.val * GaussianShiftedPartition.representative (p^(3-x.1.val)) x.2.1)

private lemma unit_rep_coprime (c) (x:CubicUnitResidue c) :
    IsCoprime c (GaussianShiftedPartition.representative c x.1) := by
  apply (isUnit_quotient_span_iff c _).mp
  simpa only [GaussianShiftedPartition.representative_spec] using x.2

private lemma cube_strata_exponents (p:Eis) (hp:Prime p) (j k:Fin 4)
    (b d) (hb:IsCoprime (p^(3-j.val)) b)
    (he:p^3∣p^j.val*b-p^k.val*d) : ¬j.val<k.val := by
  intro hjk
  have h3:p^(j.val+1)∣p^j.val*b:=by
    simpa  using dvd_add ((pow_dvd_pow p (show j.val+1≤3 by omega)).trans he) (dvd_mul_of_dvd_left (pow_dvd_pow p (show j.val+1≤k.val by omega)) d)
  rw [pow_succ] at h3
  exact (hp.coprime_iff_not_dvd.mp (hb.of_isCoprime_of_dvd_left
        (dvd_pow_self p (by omega)))) ((mul_dvd_mul_iff_left (pow_ne_zero j.val hp.ne_zero)).mp h3)

def cubeResidueStrataEquiv (p:Eis) (hp:Prime p) (hprimary:lambda^2∣p-1) :
    CubeResidueStrata p≃(Eis⧸Ideal.span {p^3}) :=
  Equiv.ofBijective (cubeResidueStratumMap p)
    ⟨by
        rintro ⟨j,b⟩ ⟨k,d⟩ he
        have hd := Ideal.mem_span_singleton.mp ((Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mp he)
        have hle:=cube_strata_exponents p hp j k _ _ (unit_rep_coprime _ b) hd
        have hge:=cube_strata_exponents p hp k j _ _ (unit_rep_coprime _ d)
          (by simpa  using dvd_neg.mpr hd)
        have hjk:j=k:=by omega
        subst k
        rw [show p^3=p^j.val*p^(3-j.val) by rw [←pow_add,Nat.add_sub_of_le (by omega)],←mul_sub] at hd
        have hbd:b=d:=by
          apply Subtype.ext
          rw [←GaussianShiftedPartition.representative_spec (p^(3-j.val)) b.1,
            ←GaussianShiftedPartition.representative_spec (p^(3-j.val)) d.1]
          exact (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mpr (Ideal.mem_span_singleton.mpr ((mul_dvd_mul_iff_left (pow_ne_zero j.val hp.ne_zero)).mp hd))
        subst d
        rfl,by
        intro r
        let a:=GaussianShiftedPartition.representative (p^3) r
        let A:SL(2,Eis):=⟨!![a,-1;1,0],by simp⟩
        obtain ⟨j,hj,N,hx,hc,hNA,hjN,hupper⟩:=cube_average_cusp_reduction A p 0 hp hprimary
        have hpow:p^3=p^j*p^(3-j):=by rw [←pow_add,Nat.add_sub_of_le hj]
        have hN10:N 1 0=p^(3-j):=by
          apply mul_left_cancel₀ (pow_ne_zero j hp.ne_zero)
          exact (show p^3=p^j*N 1 0 by simpa [A] using hc).symm.trans hpow
        let b:CubicUnitResidue (p^(3-j)):=⟨Ideal.Quotient.mk _ (N 0 0),
          (isUnit_quotient_span_iff _ _).mpr (by
              refine ⟨-N 0 1,N 1 1,?_⟩
              have hd:N 0 0*N 1 1-N 0 1*N 1 0=1:=by
                simpa only [Matrix.det_fin_two] using N.property
              grind)⟩
        refine ⟨⟨⟨j,by omega⟩,b⟩,?_⟩
        rw [←GaussianShiftedPartition.representative_spec (p^3) r]
        apply (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mpr
        apply Ideal.mem_span_singleton.mpr
        change p^3∣p^j*GaussianShiftedPartition.representative (p^(3-j)) b.1-a
        rw [show a=p^j*N 0 0 by simpa [A] using hx,←mul_sub,hpow]
        exact mul_dvd_mul_left (p^j) (gaussRep_mk_congr (p^(3-j)) (N 0 0))⟩

end

open CubicJacobiGlobal

variable (p C : Eis)

def cubeStratumSymbol (j:Fin 4) (b:CubicUnitResidue (p^(3-j.val)))  :=
  eisEmbedding (symbol (GaussianShiftedPartition.representative (p^(3-j.val)) b.1*C) (p^(3-j.val)))

lemma unit_stratum_symbol_gauss (hp:lambda^2∣p-1) (n:ℕ) :
    ∑' b:CubicUnitResidue (p^n),
      eisEmbedding (symbol (GaussianShiftedPartition.representative (p^n) b.1*C) (p^n)) =
      cubicUnitGaussSum 0 (p^n)*eisEmbedding (symbol C (p^n)) := by
  rw [cubicUnitGaussSum]
  simp only [mul_zero,residueAdditive,map_zero,cuspFrequency,zero_div,zero_mul,
    AddChar.map_zero_eq_one,mul_one]
  rw [←tsum_mul_right]
  apply tsum_congr
  intro b
  rw [symbol_mul_numerator _ _ _ (primary_pow_congruence p hp n),map_mul]

lemma cubeStratumSymbol_sum (hp:Prime p) (hprimary:lambda^2∣p-1)
    (hC:IsCoprime C p) (j:Fin 4) :
    ∑' b:CubicUnitResidue (p^(3-j.val)), cubeStratumSymbol p C j b =
      if j=0 then (Ideal.absNorm (Ideal.span {p}):ℂ)^2*((Ideal.absNorm (Ideal.span {p}):ℂ)-1)
      else if j=3 then 1 else 0 := by
  have h3:eisEmbedding (symbol C (p^3))=1:=by
    rw [cubicSymbol_pow_denominator,symbol_cube_of_isCoprime C p hprimary hC,map_one]
  unfold cubeStratumSymbol
  rw [unit_stratum_symbol_gauss p C hprimary _]
  fin_cases j
  · have hh:=cubicUnitGaussSum_prime_power_zero p hp hprimary 2
    grind
  · have hh:=cubicUnitGaussSum_prime_power_zero p hp hprimary 1
    grind
  · have hh:=cubicUnitGaussSum_prime_power_zero p hp hprimary 0
    grind
  · simp

end CubicEisenstein

namespace CubicKubota

open CubicJacobiGlobal

lemma comparison_primary (A N:SL(2,Eis)) (hNA:N*A⁻¹∈levelThree)
    (hA:lambda^2∣A 0 0-1) : lambda^2∣N 0 0-1 := by
  simpa  using dvd_add (lambda_sq_dvd_three.trans (show (3:Eis)∣N 0 0-A 0 0 by
      have hh:Matrix.SpecialLinearGroup.map (n:=Fin 2)
          (Ideal.Quotient.mk (Ideal.span {3})) (N*A⁻¹)=1:=hNA
      rw [map_mul,map_inv] at hh
      exact Ideal.mem_span_singleton.mp ((Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mp (congrArg (fun B=>B 0 0) (mul_inv_eq_one.mp hh))))) hA

lemma comparison_levelTwo (A:levelTwo) (N)
    (hNA:N*(A:SL(2,Eis))⁻¹∈levelThree) : N∈levelTwo := by
  simpa  using Subgroup.mul_mem levelTwo (levelThree_le_levelTwo hNA) A.property

lemma levelTwo_cube_zero_phase (A N:levelTwo) (p q:Eis)
    (hp:lambda^2∣p-1)
    (hA:lambda^2∣ (A:SL(2,Eis)) 0 0 -1)
    (hN:lambda^2∣ (N:SL(2,Eis)) 0 0 -1)
    (hx:(A:SL(2,Eis)) 0 0+3*q*(A:SL(2,Eis)) 1 0=(N:SL(2,Eis)) 0 0)
    (hc:(N:SL(2,Eis)) 1 0=p^3*(A:SL(2,Eis)) 1 0)
    (hNA: N *(A:SL(2,Eis))⁻¹∈levelThree) :
    complexCharacter ⟨N *(A:SL(2,Eis))⁻¹,hNA⟩=1 := by
  have hb:=levelTwo_cube_phase_balance A N p q 0 hp hA hN (by simpa using hx) (by simpa using hc)
  simp only [pow_zero,mul_one,Nat.sub_zero,show eisEmbedding (symbol ((N:SL(2,Eis)) 0 0) p)^3=1 by rw [←map_pow,symbol_cube_of_isCoprime _ _ hp (by
      refine ⟨(N:SL(2,Eis)) 1 1,-(N:SL(2,Eis)) 0 1*p^2*(A:SL(2,Eis)) 1 0,?_⟩
      have hd:(N:SL(2,Eis)) 0 0*(N:SL(2,Eis)) 1 1-
          (N:SL(2,Eis)) 0 1*(N:SL(2,Eis)) 1 0=1:=by
        simpa only [Matrix.det_fin_two] using (N:SL(2,Eis)).property
      grind),map_one]] at hb
  have hcomp:=levelTwo_comparison_character A N hNA
  have hbase:levelTwoComplexCharacter A≠0:=by
    intro he
    have hh:=levelTwoComplexCharacter_cube A
    grind
  grind

lemma cube_exponent_zero_of_lower_divisible (A N:SL(2,Eis)) (p q) (j)
    (hp:Prime p) (hC:p∣A 1 0)
    (hx:A 0 0+3*q*A 1 0=p^j*N 0 0) : j=0 := by
  by_contra hj
  exact hp.not_isUnit (isUnit_of_dvd_one (by
      have hh:=dvd_sub (dvd_mul_of_dvd_left (by
          simpa  using dvd_sub (show p∣A 0 0+3*q*A 1 0 by
              rw [hx]
              exact dvd_mul_of_dvd_left (dvd_pow_self p hj) (N 0 0)) (dvd_mul_of_dvd_right hC (3*q))) (A 1 1)) (dvd_mul_of_dvd_right hC (A 0 1))
      have hd:A 0 0*A 1 1-A 0 1*A 1 0=1:=by
        simpa only [Matrix.det_fin_two] using A.property
      grind))

end CubicKubota

namespace CubicEisenstein

open CubicJacobiGlobal

def cubeCuspAffineEquiv (p A C:Eis) (hprimary:lambda^2∣p-1) (hC:IsCoprime C p) :
    (Eis⧸Ideal.span {p^3})≃(Eis⧸Ideal.span {p^3}) := by
  let a:=Ideal.Quotient.mk (Ideal.span {p^3}) A
  let u:Units (Eis⧸Ideal.span {p^3}):=(show IsUnit (Ideal.Quotient.mk (Ideal.span {p^3}) (3*C)) by
      obtain ⟨t,ht⟩:=(three_dvd_primary_sub_one p hprimary)
      apply (isUnit_quotient_span_iff _ _).mpr
      exact (show IsCoprime p (3:Eis) by
          refine ⟨1,-t,?_⟩
          linear_combination ht).pow_left.mul_right hC.symm.pow_left).unit
  exact {
    toFun:=fun r=>a+(u:_) * r
    invFun:=fun r=>(↑u⁻¹:_)*(r-a)
    left_inv:=by
      intro r
      simp
    right_inv:=by
      intro r
      simp }

variable (p A C : Eis)

lemma cubeCuspAffineEquiv_apply (hprimary:lambda^2∣p-1) (hC:IsCoprime C p)
    (r) :
    cubeCuspAffineEquiv p A C hprimary hC r=
      Ideal.Quotient.mk (Ideal.span {p^3}) A+
        Ideal.Quotient.mk (Ideal.span {p^3}) (3*C)*r := by
  rfl

lemma cubeCuspAffineEquiv_mk (q) (hprimary:lambda^2∣p-1) (hC:IsCoprime C p) :
    cubeCuspAffineEquiv p A C hprimary hC (Ideal.Quotient.mk _ q)=
      Ideal.Quotient.mk (Ideal.span {p^3}) (A+3*q*C) := by
  rw [cubeCuspAffineEquiv_apply]
  simp only [map_add,map_mul]
  ring

end CubicEisenstein

namespace CubicKubota

open CubicEisenstein CubicJacobiGlobal

structure CubeCuspData (A:SL(2,Eis)) (p q:Eis) where
  exponent : Fin 4
  matrix : SL(2,Eis)
  first : A 0 0+3*q*A 1 0=p^exponent.val*matrix 0 0
  second : p^3*A 1 0=p^exponent.val*matrix 1 0
  congruent : matrix*A⁻¹∈levelThree

def actualCubeCuspData (A:SL(2,Eis)) (p q:Eis) (hp:Prime p) (hprimary:lambda^2∣p-1) :
    CubeCuspData A p q := by
  let h:=cube_average_cusp_reduction A p q hp hprimary
  let j:=Classical.choose h
  have hj:j≤3:=by grind
  let N:=Classical.choose (Classical.choose_spec h).2
  have hN:=(Classical.choose_spec (Classical.choose_spec h).2)
  exact ⟨⟨j,by omega⟩,N,hN.1,hN.2.1,hN.2.2.1⟩

namespace CubeCuspData

variable {A:SL(2,Eis)} {p q:Eis}

section
variable (d : CubeCuspData A p q) (hp : p≠0)
include hp

lemma lower_eq :
    d.matrix 1 0=p^(3-d.exponent.val)*A 1 0 := by
  apply mul_left_cancel₀ (pow_ne_zero d.exponent.val hp)
  rw [←d.second,←mul_assoc,←pow_add,Nat.add_sub_of_le (by omega)]

lemma unit_top :
    IsUnit (Ideal.Quotient.mk (Ideal.span {p^(3-d.exponent.val)}) (d.matrix 0 0)) := by
  apply (isUnit_quotient_span_iff _ _).mpr
  refine ⟨-d.matrix 0 1*A 1 0,d.matrix 1 1,?_⟩
  have hd:d.matrix 0 0*d.matrix 1 1-d.matrix 0 1*d.matrix 1 0=1:=by
    simpa only [Matrix.det_fin_two] using d.matrix.property
  rw [d.lower_eq hp] at hd
  linear_combination hd

end

section
variable (d : CubeCuspData A p q) (hp : p≠0)

def stratum : CubeResidueStrata p :=
  ⟨d.exponent,⟨Ideal.Quotient.mk _ (d.matrix 0 0),d.unit_top hp⟩⟩

lemma stratum_map :
    cubeResidueStratumMap p (d.stratum hp)=
      Ideal.Quotient.mk (Ideal.span {p^3}) (A 0 0+3*q*A 1 0) := by
  apply (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mpr
  apply Ideal.mem_span_singleton.mpr
  change p^3∣p^d.exponent.val*GaussianShiftedPartition.representative
    (p^(3-d.exponent.val)) (Ideal.Quotient.mk _ (d.matrix 0 0))-(A 0 0+3*q*A 1 0)
  rw [d.first,←mul_sub, show p^3=p^d.exponent.val*p^(3-d.exponent.val) by rw [←pow_add,Nat.add_sub_of_le (by omega)]]
  exact mul_dvd_mul_left _ (gaussRep_mk_congr _ _)

end

lemma comparison_phase (A2:levelTwo) (d:CubeCuspData (A2:SL(2,Eis)) p q)
    (hp:Prime p) (hprimary:lambda^2∣p-1)
    (hA:lambda^2∣ (A2:SL(2,Eis)) 0 0 -1)
    (hC:IsCoprime ((A2:SL(2,Eis)) 1 0) p) :
    complexCharacter ⟨d.matrix*(A2:SL(2,Eis))⁻¹,d.congruent⟩ =
      cubeStratumSymbol p ((A2:SL(2,Eis)) 1 0) d.exponent (d.stratum hp.ne_zero).2 := by
  let N2:levelTwo:=⟨d.matrix,comparison_levelTwo A2 d.matrix d.congruent⟩
  rw [show complexCharacter ⟨(N2:SL(2,Eis))*(A2:SL(2,Eis))⁻¹,d.congruent⟩ = eisEmbedding (symbol ((N2:SL(2,Eis)) 0 0 * (A2:SL(2,Eis)) 1 0) p)^(3-d.exponent.val) by
      let a:=eisEmbedding (symbol ((A2:SL(2,Eis)) 1 0) p)
      let b:=eisEmbedding (symbol ((N2:SL(2,Eis)) 0 0) p)
      have hpow:a^d.exponent.val*a^(3-d.exponent.val)=1:=by rw [←pow_add,Nat.add_sub_of_le (by omega),show a^3=1 by
          rw [←map_pow,symbol_cube_of_isCoprime _ _ hprimary hC,map_one]]
      have hbal:=levelTwo_cube_phase_balance A2 N2 p q d.exponent.val hprimary hA (comparison_primary _ _ d.congruent hA) d.first (d.lower_eq hp.ne_zero)
      have he:levelTwoComplexCharacter N2=levelTwoComplexCharacter A2*(b*a)^(3-d.exponent.val):=by
        calc
          _=levelTwoComplexCharacter N2*(a^d.exponent.val*a^(3-d.exponent.val)):=by grind
          _=_:=(mul_assoc _ _ _).symm
          _= levelTwoComplexCharacter A2*b^(3-d.exponent.val) *a^(3-d.exponent.val):=by grind
          _=_:=by ring
      have hcomp:=levelTwo_comparison_character A2 N2 d.congruent
      have hbase:levelTwoComplexCharacter A2≠0:=by
        intro he
        have hh:=levelTwoComplexCharacter_cube A2
        grind
      rw [symbol_mul_numerator _ _ _ hprimary,map_mul]
      grind]
  unfold cubeStratumSymbol
  rw [←map_pow,←cubicSymbol_pow_denominator]
  apply congrArg eisEmbedding
  apply symbol_congr
  change p^(3-d.exponent.val)∣d.matrix 0 0* (A2:SL(2,Eis)) 1 0 -
    GaussianShiftedPartition.representative (p^(3-d.exponent.val))
      (Ideal.Quotient.mk _ (d.matrix 0 0))* (A2:SL(2,Eis)) 1 0
  convert dvd_mul_of_dvd_left (dvd_neg.mpr (gaussRep_mk_congr (p^(3-d.exponent.val)) (d.matrix 0 0))) ((A2:SL(2,Eis)) 1 0) using 1 ; ring
