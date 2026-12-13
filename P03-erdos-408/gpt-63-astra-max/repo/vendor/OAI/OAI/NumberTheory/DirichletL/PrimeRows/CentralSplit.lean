module

public import OAI.NumberTheory.DirichletL.PrimeRows.MarkedExclusions
public import OAI.NumberTheory.DirichletL.Detector.RayPhaseAmplitude
public import OAI.NumberTheory.DirichletL.Detector.HighRowsCentralRamifiedQuotient
public import OAI.NumberTheory.DirichletL.PrimeRows.TupleSums

@[expose] public noncomputable section

namespace OAI.SevenEighths.ProbeHighRowFamily

section
open scoped Classical
open HeckeFamily HeckeInverseAmplification ProbePhysical CanonicalQuadraticSieve

section
variable (S : HeckeIdeals) (η : Character) (u : FreeRow) (P : PrimeIdeal) (x w z : ℂ)

def supportedCorrection : ℂ :=
  if hs : Supported P.val then
    if P.val∣⟮u.val⟯ then ramifiedCorrection η u P hs x w z
    else idealUnramifiedCorrection η u P x w z
  else 1

def excludedCorrection : ℂ :=
  if P.val∈S then 1 else supportedCorrection η u P x w z

end

section
variable (eps : ℝ) (S : HeckeIdeals) (hS : SourceExclusions S) (htail : FirstTail eps S)
  (T : Finset PrimeIdeal) (hT : ∀P∈T,P.val∉S) (η : Character) (u : FreeRow) (x w z : ℂ)
  (hx : (51/100:ℝ)≤x.re) (hz : (17/50:ℝ)≤z.re) (hw : -(1/100:ℝ)≤w.re) (hxw : 1+eps≤x.re+w.re)
include htail hx hz hw hxw

theorem continuedCorrection_first_hasProd :
    HasProd (excludedCorrection S η u · x w z)
      <| continuedCorrection S hS η u x w z := by
  have hsub : HasProd (fun P : {P : PrimeIdeal // P.val∉S}=>
      excludedCorrection S η u P.val x w z) <| continuedCorrection S hS η u x w z := by
    convert (ramifiedFactor_hasProd S hS η u x w z |>.mul
      (unramifiedProduct_first_multipliable eps S htail η u x w z hx hz hw hxw).hasProd) using 1
    · funext P
      simp only [excludedCorrection,ite_eq_right P.property,supportedCorrection,dite_eq_left <| outside_prime_supported S hS.bad P.val P.property,
        ramifiedFactor,unramifiedFactor]
      split_ifs <;> simp
    · rfl
  exact Subtype.val_injective.hasProd_iff (fun P hP=>by
    simp [excludedCorrection,show P.val∈S by
      by_contra hn
      exact hP ⟨⟨P,hn⟩,rfl⟩]) |>.mp hsub

include hT in
theorem continuedCorrection_restore :
    continuedCorrection S hS η u x w z=
      continuedCorrection (markExclusions S T) (markedSourceExclusions S hS T) η u x w z*
        ∏P∈T,supportedCorrection η u P x w z := by
  have hlarge := continuedCorrection_first_hasProd eps S hS htail η u x w z hx hz hw hxw
  have hsmall := continuedCorrection_first_hasProd eps (markExclusions S T)
    (markedSourceExclusions S hS T) (marked_firstTail eps S htail T)
    η u x w z hx hz hw hxw
  have hfinite : HasProd (fun P : PrimeIdeal=>if P∈T then supportedCorrection η u P x w z else 1)
      <| ∏P∈T,supportedCorrection η u P x w z := by
    simpa only [Finset.prod_ite_mem,Finset.inter_self] using (hasProd_prod_of_ne_finset_one (s:=T)
      (f:=fun P : PrimeIdeal=>if P∈T then supportedCorrection η u P x w z else 1)
      (L:=SummationFilter.unconditional PrimeIdeal) fun P hP=>ite_eq_right hP)
  apply hlarge.unique
  convert hsmall.mul hfinite using 1
  funext P
  simp only [excludedCorrection,mem_markExclusions]
  by_cases hp : P∈T
  · simp [hp,hT P hp]
  · simp [hp]

end
open scoped Topology
open Filter ProbeRaySlots

theorem central_pool_good_eventually (η : Character) (e c b dmin rmin : ℝ)
    (he : 0<e) (hc : 0<c) (hcb : c≤b) (hd : 0<dmin) (hr : 0<rmin) :
    ∀ᶠ Z : ℝ in atTop,∀(C : Set HeckeIdeal) (S : HeckeIdeals) (d r : ℝ),dmin≤d → rmin≤r →
      ∀P∈pool C S c b <| (Z^d)^r,P.val∉S ∧ IsCoprime P.val η.modulus ∧
        (480:ℝ)≤P.val.absNorm ∧ 198*(P.val.absNorm:ℝ)^(-10*e)≤1/2 := by
  obtain ⟨Q0,hQ0,hsmall⟩ := ProbeEuler.central_correction_threshold e he
  have ht := tendsto_rpow_atTop (mul_pos hd hr) |>.const_mul_atTop hc
  filter_upwards [eventually_ge_atTop (1:ℝ),ht.eventually (eventually_ge_atTop Q0),
    ht.eventually (eventually_gt_atTop (η.modulus.absNorm:ℝ))] with Z hZ hQ hη
  intro C S d r hdd hrr P hP
  have hZp := zero_lt_one.trans_le hZ
  have hle : c*Z^(dmin*rmin)≤c*(Z^d)^r := by
    rw [←Real.rpow_mul hZp.le]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hZ
      <| mul_le_mul hdd hrr hr.le (hd.trans_le hdd).le) hc.le
  have hl := pool_norm_bounds C S hc.le hcb (Real.rpow_pos_of_pos (Real.rpow_pos_of_pos hZp _) _) P hP |>.1
  have hq : Q0≤(P.val.absNorm:ℝ) := hQ.trans <| hle.trans <| by linarith
  exact ⟨(mem_pool C S c b _ P).mp hP |>.2.2.2,
    prime_coprime_of_norm_gt η P <| hη.trans_le <| hle.trans <| by linarith,hQ0.trans hq,hsmall _ hq⟩

end

section
open HeckeFamily HeckeInverseAmplification ProbePhysical ProbeEuler ProbeRow
open CanonicalQuadraticSieve CanonicalRowCompletion CompletedGauss

theorem actual_central_ramified_normalized (η : Character) (u : FreeRow) (P : PrimeIdeal)
    (hs : Supported P.val) (hP : P.val∣⟮u.val⟯) (hQ : (4:ℝ)≤P.val.absNorm)
    (alpha eps : ℝ) (x w z : ℂ)
    (hsmall : 198*(P.val.absNorm:ℝ)^(-10*eps)≤1/2)
    (halpha : (51/100:ℝ)≤alpha) (halpha1 : alpha≤1) (heps : 0<eps) (heps1 : eps≤1/1000)
    (hx : x.re=alpha+16*eps) (hw : w.re=1-alpha-6*eps) (hz : z.re=17/50) :
    1/2≤‖ramifiedCorrection η u P hs x w z‖ ∧
    (P.val.absNorm:ℝ) ^ᵣ (-1)*
      ‖continuedCompensatedLocal η u P hs x w z
        (star (idealCoeff η P.val)*(P.val.absNorm:ℂ)^x) ((P.val.absNorm:ℂ)^(-w)) /
        ramifiedCorrection η u P hs x w z‖≤
      800*(P.val.absNorm:ℝ)^(-(1/2:ℝ))+
        (if 2≤multiplicity (primaryGenerator P.val) u.val then 12*(P.val.absNorm:ℝ)^(-w.re) else 0) := by
  let p := primaryGenerator P.val
  have hp := supported_primeGenerator_prime P hs
  have hspan := span_primaryGenerator_of_supported P.val hs
  let := PrincipalIdealRing.isMaximal_of_irreducible hp.irreducible
  have hsp := hspan.symm ▸ hs
  have hg := supported_prime_data p hp hsp
  have ha : ‖actualACube η p‖≤1 := by
    have h := actualAPhase_norm_le_one η p
    rw [←actualACube_sq,norm_pow] at h
    nlinarith [norm_nonneg (actualACube η p)]
  have hρ := actualSextic_unit_six p (unitPart u p hp) hg.1 hg.2 <| unitPart_coprime u p hp
  have hnorm : Ideal.absNorm ⟮p⟯=P.val.absNorm := congrArg Ideal.absNorm hspan
  constructor
  · have hb := ramifiedClosed_central_lower p hp hg.1 hg.2 _ _ _ x w z alpha eps
      (hspan.symm ▸ hQ) (by simpa only [hnorm] using hsmall) (targetMonoid_norm_le_one η p) ha hρ
      halpha halpha1 heps heps1 hx hw hz (multiplicity p u.val) <| multiplicity_lt_six u p hp
    exact hb
  · rw [continuedCompensatedLocal_ramified η u P hs hP x w z]
    have hb := ramifiedSelected_central_quotient p hp hg.1 hg.2 _ _ _ x w z alpha eps
      (hspan.symm ▸ hQ) (by simpa only [hnorm] using hsmall) (targetMonoid_norm_le_one η p) ha hρ
      halpha halpha1 heps heps1 hx hw hz (multiplicity p u.val) <| multiplicity_lt_six u p hp
    dsimp only at hb
    simpa only [ramifiedCorrection,p,hnorm] using hb

end

section
open scoped Classical
open HeckeFamily HeckeInverseAmplification ProbePhysical CanonicalQuadraticSieve
open CanonicalRowCompletion CompletedGauss

lemma row_phase_norm_one_of_not_dvd (u : FreeRow) (P : PrimeIdeal)
    (hs : Supported P.val) (hn : ¬P.val∣⟮u.val⟯) :
    ‖idealRowHom u.val P.val‖=1 := by
  let p := primaryGenerator P.val
  have hp := supported_primeGenerator_prime P hs
  have hspan := span_primaryGenerator_of_supported P.val hs
  let := PrincipalIdealRing.isMaximal_of_irreducible hp.irreducible
  have hg := supported_prime_data p hp <| hspan.symm ▸ hs
  have hu := hp.irreducible.coprime_iff_not_dvd.mpr (by
    intro hd
    apply hn
    rw [Ideal.dvd_iff_le,←hspan,Ideal.span_singleton_le_span_singleton]
    exact hd) |>.symm
  rw [show idealRowHom u.val P.val=actualSextic ⟮p⟯ hg.1 (Ideal.Quotient.mk _ u.val) by
    rw [←hspan,idealRowHom_prime u.val ⟮p⟯ hg.1]]
  exact Complex.norm_eq_one_of_pow_eq_one (actualSextic_unit_six p u.val hg.1 hg.2 hu) <| by decide

end
open HeckeFamily HeckeInverseAmplification ProbePhysical ProbeEuler CanonicalQuadraticSieve
open CanonicalRowCompletion CompletedGauss

theorem actual_central_unramified_normalized (η : Character) (u : FreeRow) (P : PrimeIdeal)
    (hs : Supported P.val) (hn : ¬P.val∣⟮u.val⟯) (hη : IsCoprime P.val η.modulus)
    (a e : ℝ) (x w z : ℂ) (hQ : (480:ℝ)≤P.val.absNorm)
    (ha : (51/100:ℝ)≤a) (ha1 : a≤1) (he : 0<e) (he1 : e≤1/1000)
    (hx : x.re=a+16*e) (hw : w.re=1-a-6*e) (hz : z.re=17/50) :
    1/2≤‖idealUnramifiedCorrection η u P x w z‖ ∧
    ‖continuedCompensatedLocal η u P hs x w z
        (star (idealCoeff η P.val)*(P.val.absNorm:ℂ)^x) ((P.val.absNorm:ℂ)^(-w)) /
      idealUnramifiedCorrection η u P x w z+star (idealRowHom u.val P.val)‖≤
        1440*(P.val.absNorm:ℝ)^(-(51/100:ℝ)) := by
  have heta := PrincipalSignalComparison.idealCoeff_norm_one_of_coprime η P.val P.property.ne_zero hη
  have hv := row_phase_norm_one_of_not_dvd u P hs hn
  have hA := actualAPhase_norm_le_one η <| primaryGenerator P.val
  constructor
  · exact unramifiedClosed_central_lower _ a e _ _ _ x w z hQ ha ha1 he he1 hA heta.le hv.le hx hw hz
  · have hQ0 : (0:ℝ)<P.val.absNorm := by linarith
    have hV : ‖coordV P.val.absNorm z‖<1 := by
      rw [coordV_norm _ hQ0]
      exact rpow_le_half _ _ (by linarith) (by rw [hz];norm_num) |>.trans_lt <| by norm_num
    have hR : ‖coordR P.val.absNorm (actualAPhase η <| primaryGenerator P.val) x z‖<1 :=
      coordR_norm_le _ hQ0 _ x z hA |>.trans_lt
        <| rpow_le_half _ _ (by linarith) (by linarith) |>.trans_lt <| by norm_num
    rw [continuedCompensatedLocal_unramified η u P hs hn x w z hV hR]
    exact unramifiedSelected_central_quotient _ a e _ _ _ x w z hQ ha ha1 he he1 hA heta hv hx hw hz

open scoped Classical

def centralNormalizedSlot (η : Character) (u : FreeRow) (P : PrimeIdeal)
    (hs : Supported P.val) (x w z : ℂ) : ℂ :=
  continuedCompensatedLocal η u P hs x w z
    (star (idealCoeff η P.val)*(P.val.absNorm:ℂ)^x) ((P.val.absNorm:ℂ)^(-w)) /
    supportedCorrection η u P x w z

def repeatedRowPrime (u : FreeRow) (P : PrimeIdeal) : Prop :=
  P.val∣⟮u.val⟯ ∧ 2≤multiplicity (primaryGenerator P.val) u.val

variable (η : Character) (u : FreeRow) (P : PrimeIdeal) (hs : Supported P.val)

section
variable (x w z : ℂ)

def centralRegularError : ℂ :=
  if repeatedRowPrime u P then 0 else
    centralNormalizedSlot η u P hs x w z+star (idealRowHom u.val P.val)

def centralRepeatedTerm : ℂ :=
  if repeatedRowPrime u P then centralNormalizedSlot η u P hs x w z else 0

theorem centralNormalizedSlot_split :
    centralNormalizedSlot η u P hs x w z=
      -star (idealRowHom u.val P.val)+centralRegularError η u P hs x w z+
        centralRepeatedTerm η u P hs x w z := by
  by_cases hp : repeatedRowPrime u P
  · simp only [centralRegularError,centralRepeatedTerm,ite_eq_left hp,row_phase_ramified u P hp.1,
      star_zero,neg_zero,zero_add]
  · simp only [centralRegularError,centralRepeatedTerm,ite_eq_right hp]
    ring

end

theorem central_actual_local_bounds (hη : IsCoprime P.val η.modulus)
    (a e : ℝ) (x w z : ℂ) (hQ : (480:ℝ)≤P.val.absNorm)
    (hsmall : 198*(P.val.absNorm:ℝ)^(-10*e)≤1/2)
    (ha : (51/100:ℝ)≤a) (ha1 : a≤1) (he : 0<e) (he1 : e≤1/1000)
    (hx : x.re=a+16*e) (hw : w.re=1-a-6*e) (hz : z.re=17/50) :
    1/2≤‖supportedCorrection η u P x w z‖ ∧
    ‖centralRegularError η u P hs x w z‖≤
      1440*(if P.val∣⟮u.val⟯ then (P.val.absNorm:ℝ) ^ᵣ (1/2)
        else (P.val.absNorm:ℝ)^(-(51/100:ℝ))) ∧
    ‖centralRepeatedTerm η u P hs x w z‖≤
      if repeatedRowPrime u P then 812*(P.val.absNorm:ℝ)^(1-w.re) else 0 := by
  have hQ0 : (0:ℝ)<P.val.absNorm := by linarith
  have hQ1 : (1:ℝ)≤P.val.absNorm := by linarith
  by_cases hd : P.val∣⟮u.val⟯
  · have hb := actual_central_ramified_normalized η u P hs hd (by linarith)
      a e x w z hsmall ha ha1 he he1 hx hw hz
    have hcorr : supportedCorrection η u P x w z=ramifiedCorrection η u P hs x w z := by
      simp [supportedCorrection,hs,hd]
    refine ⟨hcorr.symm ▸ hb.1,?_,?_⟩
    · by_cases hj : 2≤multiplicity (primaryGenerator P.val) u.val
      · simp [centralRegularError,repeatedRowPrime,hd,hj]
        positivity
      · rw [centralRegularError,ite_eq_right fun h=>hj h.2,row_phase_ramified u P hd,star_zero,add_zero,ite_eq_left hd]
        have h := hb.2
        simp only [ite_eq_right hj,add_zero] at h
        have hn : ‖centralNormalizedSlot η u P hs x w z‖≤800*(P.val.absNorm:ℝ) ^ᵣ (1/2) := by
          dsimp only [centralNormalizedSlot]
          rw [hcorr]
          have hm := mul_le_mul_of_nonneg_left h hQ0.le
          have hpow : (P.val.absNorm:ℝ)*(P.val.absNorm:ℝ) ^ᵣ (-1)=1 := by
            rw [Real.rpow_neg_one];exact mul_inv_cancel₀ hQ0.ne'
          have hp2 : (P.val.absNorm:ℝ)*(P.val.absNorm:ℝ)^(-(1/2:ℝ))=
              (P.val.absNorm:ℝ) ^ᵣ (1/2) := by
            conv_lhs => lhs;rw [←Real.rpow_one (P.val.absNorm:ℝ)]
            rw [←Real.rpow_add hQ0];norm_num
          rw [←mul_assoc,hpow,one_mul,
            mul_left_comm (P.val.absNorm:ℝ) 800,hp2] at hm
          exact hm
        exact hn.trans <| mul_le_mul_of_nonneg_right (by norm_num) <| Real.rpow_nonneg hQ0.le _
    · by_cases hj : 2≤multiplicity (primaryGenerator P.val) u.val
      · have hp : repeatedRowPrime u P := ⟨hd,hj⟩
        rw [centralRepeatedTerm,ite_eq_left hp,ite_eq_left hp]
        have h := hb.2
        rw [ite_eq_left hj] at h
        have hpow : (P.val.absNorm:ℝ)^(-(1/2:ℝ))≤(P.val.absNorm:ℝ)^(-w.re) := by
          apply Real.rpow_le_rpow_of_exponent_le hQ1
          rw [hw];linarith
        have hn : (P.val.absNorm:ℝ) ^ᵣ (-1)*‖centralNormalizedSlot η u P hs x w z‖≤
            812*(P.val.absNorm:ℝ)^(-w.re) := by
          dsimp only [centralNormalizedSlot];rw [hcorr]
          nlinarith
        have hm := mul_le_mul_of_nonneg_left hn hQ0.le
        have hi : (P.val.absNorm:ℝ)*(P.val.absNorm:ℝ) ^ᵣ (-1)=1 := by
          rw [Real.rpow_neg_one];exact mul_inv_cancel₀ hQ0.ne'
        have heq : (P.val.absNorm:ℝ)*(P.val.absNorm:ℝ)^(-w.re)=
            (P.val.absNorm:ℝ)^(1-w.re) := by
          conv_lhs => lhs;rw [←Real.rpow_one (P.val.absNorm:ℝ)]
          rw [←Real.rpow_add hQ0]; congr 1
        rw [←mul_assoc,hi,one_mul] at hm
        linarith
      · have hp : ¬repeatedRowPrime u P := fun h=>hj h.2
        simp only [centralRepeatedTerm,ite_eq_right hp,norm_zero,le_refl]
  · have hb := actual_central_unramified_normalized η u P hs hd hη a e x w z hQ
      ha ha1 he he1 hx hw hz
    have hc : supportedCorrection η u P x w z=idealUnramifiedCorrection η u P x w z := by
      simp [supportedCorrection,hs,hd]
    have hp : ¬repeatedRowPrime u P := fun h=>hd h.1
    refine ⟨hc.symm ▸ hb.1,?_,?_⟩
    · simpa only [centralRegularError,ite_eq_right hp,centralNormalizedSlot,hc,ite_eq_right hd] using hb.2
    · simp only [centralRepeatedTerm,ite_eq_right hp,norm_zero,le_refl]

end OAI.SevenEighths.ProbeHighRowFamily
