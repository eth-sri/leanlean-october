module

public import OAI.NumberTheory.DirichletL.Detector.InitialScales
public import OAI.NumberTheory.DirichletL.PrimeRows.Euler
public import OAI.NumberTheory.DirichletL.Hecke.RowNonprincipal
public import OAI.NumberTheory.DirichletL.Hecke.UnitRows
public import OAI.NumberTheory.DirichletL.UnitSexticWitness

@[expose] public noncomputable section

namespace OAI.SevenEighths.ProbeHighRowFamily

section
open MeasureTheory Set ProbePhysical ProbeMellinBoundary

lemma two_height_bound (t v w : ℝ) :
    (3+|t|)^2*(3+|w|)^2≤81*jointHeight t v w^4 := by
  have ht : 3+|t|≤3*jointHeight t v w := by
    unfold jointHeight
    linarith [abs_nonneg t,abs_nonneg v,abs_nonneg w]
  have hw : 3+|w|≤3*jointHeight t v w := by
    unfold jointHeight
    linarith [abs_nonneg t,abs_nonneg v,abs_nonneg w]
  calc
    _ ≤ (3*jointHeight t v w)^2*(3*jointHeight t v w)^2 := by gcongr
    _ = _ := by ring

theorem source_profile_integral_bound (W0 W1 : 𝒮ℂ)
    (a0 b0 a1 b1 : ℝ) (ha0 : 0<a0) (ha1 : 0<a1)
    (hW0 : Function.support W0⊆Icc a0 b0) (hW1 : Function.support W1⊆Icc a1 b1)
    (slo shi zlo zhi wlo whi : ℝ) (hzlo : 0<zlo) :
    ∃C : ℝ,0<C ∧ ∀σ∈Icc slo shi,∀r∈Icc zlo zhi,∀υ∈Icc wlo whi,
      ∀X Y Z : ℝ,0<X → 0<Y → 0<Z → ∀A : ℝ,0≤A → ∀F : HeightSpace→ℝ,
      AEStronglyMeasurable F heightMeasure → (∀p,0≤F p) →
      (∀p,F p≤A*(3+|p.1.1|)^2*(3+|p.2|)^2) →
      Integrable (fun p=>‖sourceMellinWeight W0 W1 X Y Z
        ((σ:ℂ)+p.1.1*Complex.I) ((υ:ℂ)+p.2*Complex.I) ((r:ℂ)+p.1.2*Complex.I)‖*F p) heightMeasure ∧
      (∫p,‖sourceMellinWeight W0 W1 X Y Z
        ((σ:ℂ)+p.1.1*Complex.I) ((υ:ℂ)+p.2*Complex.I) ((r:ℂ)+p.1.2*Complex.I)‖*F p ∂heightMeasure)
        ≤C*A*(X^(1/2-r)*Z^(σ+r-1)*Y^(υ-1)) := by
  obtain ⟨D,hD,hM⟩ := profile_uniform_moments W0 W1 a0 b0 a1 b1 ha0 ha1 hW0 hW1
    slo shi zlo zhi wlo whi hzlo 4
  refine ⟨81*D,by positivity,?_⟩
  intro σ hσ r hr υ hυ X Y Z hX hY hZ A hA F hF hF0 hFb
  let E := X^(1/2-r)*Z^(σ+r-1)*Y^(υ-1)
  have hE : 0≤E := by dsimp [E];positivity
  let M := fun p=>jointHeight p.1.1 p.1.2 p.2^4*‖onLines W0 W1 σ r υ p‖
  have hMi := (hM σ hσ r hr υ hυ).1
  have hMb := (hM σ hσ r hr υ hυ).2
  let f := fun p=>‖sourceMellinWeight W0 W1 X Y Z
    ((σ:ℂ)+p.1.1*Complex.I) ((υ:ℂ)+p.2*Complex.I) ((r:ℂ)+p.1.2*Complex.I)‖*F p
  have hfm :=
    (sourceMellinWeight_initial_continuous W0 W1 a1 b1 ha1 hW1 X Y Z hX hY hZ
      σ r υ (hzlo.trans_le hr.1)).norm.aestronglyMeasurable.mul hF
  have hf0 (p : HeightSpace) : 0≤f p := mul_nonneg (norm_nonneg _) (hF0 p)
  have hfb (p : HeightSpace) : f p≤(E*A*81)*M p := by
    have h1 := (hFb p).trans (by
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_left (two_height_bound p.1.1 p.1.2 p.2) hA)
    have hs : ‖sourceMellinWeight W0 W1 X Y Z ((σ:ℂ)+p.1.1*Complex.I)
        ((υ:ℂ)+p.2*Complex.I) ((r:ℂ)+p.1.2*Complex.I)‖=E*‖onLines W0 W1 σ r υ p‖ := by
      rw [sourceMellinWeight_eq_scale,norm_mul,sourceScale_norm X Y Z hX hY hZ]
      simp [E,onLines]
    dsimp only [f]
    rw [hs]
    exact le_of_le_of_eq (mul_le_mul_of_nonneg_left h1 (mul_nonneg hE (norm_nonneg _))) (by ring)
  have hfi : Integrable f heightMeasure := (hMi.const_mul (E*A*81)).mono' hfm
    (Filter.Eventually.of_forall fun p=>by rw [Real.norm_eq_abs,abs_of_nonneg (hf0 p)];exact hfb p)
  refine ⟨hfi,?_⟩
  exact le_trans (le_of_le_of_eq (integral_mono hfi (hMi.const_mul _) hfb) (integral_const_mul _ _)) (le_of_le_of_eq (mul_le_mul_of_nonneg_left hMb (by positivity)) (by ring))

end
open scoped Classical
open HeckeFamily HeckeInverseAmplification ProbePhysical CanonicalRowCompletion
open CanonicalQuadraticSieve UniqueFactorizationMonoid

lemma rawRow_elementCoeff (u : FreeRow) (n : HeckeO) :
    elementCoeff (rawRow u) n = rowTwist (HeckeRowClosure.elementHom
      <| fixedSourcePrincipal ∅ <| by simp) rowMaskElement 1 u.val n :=
  Classical.choose_spec (HeckeRowClosure.exists_row_character_with_conductor
    (fixedSourcePrincipal ∅ <| by simp) rowMaskElement 1 u.val
    rowMaskElement_ne_zero one_ne_zero u.property.1 (dvd_mul_left _ _) <| dvd_mul_right _ _) |>.2 n

lemma rowCharacter_principal_iff (S : HeckeIdeals) (hS : ∀P∈S,Prime P) (u : FreeRow) :
    (rowCharacter S hS u).residue=1 ↔ (rawRow u).residue=1 :=
  HeckeFiniteDeletion.principal_iff_of_mask _ _ <| excludePrimes_mask (rawRow u) S hS

lemma supported_coprime_row_fixed (r : HeckeO) (hr : Supported ⟮r⟯) :
    IsCoprime ⟮r⟯
      <| (fixedSourcePrincipal ∅ <| by simp).modulus*⟮rowMaskElement⟯*
        ⟮(72:HeckeO)⟯ := by
  have hl :=
    PrimaryIdealUnitReindex.lambda_prime_actual.irreducible.coprime_iff_not_dvd.mpr
      (supported_span_iff r |>.mp hr).1
  have h2 : IsCoprime (2:HeckeO) r := negative_two_prime.irreducible.coprime_iff_not_dvd.mpr
    (by simpa only [neg_dvd] using supported_span_iff r |>.mp hr |>.2) |>.of_isCoprime_of_dvd_left ⟨-1,by ring⟩
  have h72 : IsCoprime (72:HeckeO) r := by
    convert h2.pow_left (m:=3) |>.mul_left <| ShortDraftCRT.nine_coprime_of_not_lambda_dvd r
      (supported_span_iff r |>.mp hr).1 using 1; norm_num
  have hm := h2.mul_left hl |>.symm
  rw [show (fixedSourcePrincipal ∅ <| by simp).modulus=(1:HeckeIdeal) by
    simp [fixedSourcePrincipal,HeckeRayFamily.character,Character.ofResidue],one_mul]
  exact Ideal.isCoprime_span_singleton_iff _ _ |>.mpr hm |>.mul_right
    <| Ideal.isCoprime_span_singleton_iff _ _ |>.mpr h72.symm

theorem rawRow_principal_supported_isUnit (u : FreeRow)
    (hu : Supported ⟮u.val⟯) (hp : (rawRow u).residue=1) : IsUnit u.val := by
  obtain ⟨v,hv⟩ := exists_supported_primary_unit u.val hu
  let r := (v:HeckeO)*u.val
  have hspan :=
    Ideal.span_singleton_mul_left_unit v.isUnit u.val
  have hr := hspan.symm ▸ hu
  have hempty : normalizedFactors ⟮r⟯=0 := by
    apply Multiset.eq_zero_iff_forall_notMem.mpr
    intro P hP
    have hd := HeckeRowNonprincipal.principal_row_multiplicity
      (fixedSourcePrincipal ∅ <| by simp) (rawRow u) rowMaskElement 1 u.val
      (dvd_mul_left _ _) (dvd_mul_right _ _) v⁻¹ 0 0 r hr hv (by
        simp [r]) (rawRow_elementCoeff u) hp P hP <| supported_coprime_row_fixed r hr |>.symm.of_isCoprime_of_dvd_right <| dvd_of_mem_normalizedFactors hP
    exact Nat.not_dvd_of_pos_of_lt (Multiset.count_pos.mpr hP) (by
      rw [hspan]
      exact u.property.2 P) hd
  have hone : (⟮u.val⟯:HeckeIdeal)=1 := by
    rw [←hspan,←Ideal.prod_normalizedFactors_eq_self hr.1,hempty,Multiset.prod_zero]
  exact Ideal.span_singleton_eq_top.mp <| by simpa using hone

lemma idealCoeff_principal_eq_one (χ : Character) (hχ : χ.residue=1)
    (I : HeckeIdeal) (hI : idealCoeff χ I≠0) : idealCoeff χ I=1 := by
  change IdealCharacter.value χ.modulus χ.residue I=1
  change IdealCharacter.value χ.modulus χ.residue I≠0 at hI
  unfold IdealCharacter.value at *
  split_ifs at * with hzero
  · exact False.elim <| hI rfl
  · rw [hχ,MulChar.one_apply <| MulChar.apply_ne_zero_iff.mp hI]

variable (S : HeckeIdeals) (hS : ∀P∈S,Prime P)
  (hbad : CanonicalQuadraticSieve.fixedBadPrimes⊆S) (u : FreeRow)
include hbad

theorem rowCharacter_unit_nonprincipal (v : HeckeOˣ) (hu : u.val=(v:HeckeO)) (hv : v≠1) :
    (rowCharacter S hS u).residue≠1 := by
  obtain ⟨P,hmax,hPS,hN,hg,hodd,hval0,hval1⟩ := UnitSexticWitness.exists_unit_witness v hv S 0
  let Q : PrimeIdeal := ⟨P,Ideal.prime_of_isPrime (by
    intro he
    simp [he] at hN) hmax.isPrime⟩
  have he : idealCoeff (rowCharacter S hS u) P=idealRowHom (v:HeckeO) P := by
    rw [rowCharacter_coeff S hS hbad,highExclusion_prime S hS Q,ite_eq_right hPS,one_mul,hu]
  intro hp
  exact hval1 <| he.symm.trans <| idealCoeff_principal_eq_one _ hp P <| he ▸ hval0

theorem rowCharacter_principal_supported_eq_one
    (hu : Supported ⟮u.val⟯) (hp : (rowCharacter S hS u).residue=1) : u.val=1 := by
  obtain ⟨v,hv⟩ := rawRow_principal_supported_isUnit u hu <| rowCharacter_principal_iff S hS u |>.mp hp
  by_contra hn
  exact rowCharacter_unit_nonprincipal S hS hbad u v hv.symm (by
    intro he
    subst v
    exact hn hv.symm) hp

end OAI.SevenEighths.ProbeHighRowFamily
