module

public import OAI.NumberTheory.DirichletL.Descent.PhysicalExponents
public import OAI.NumberTheory.DirichletL.Descent.ChildCutoff

public section

namespace OAI.SevenEighths.InverseMoment

open ActualEisensteinCubic FirstPassCubeLabels SecondPassArithmetic

open ConcreteTraceCRT (eisEmbedding)

noncomputable section

local notation "O" => ActualEisensteinCubic.O

lemma first_whole_frequency_numeric (K P dn an cn a1 a2 sn tn hn L : ℝ)
    (hK : 0<K) (hP : 0<P) (hdn : 0<dn) (han : 0<an)
    (hcn : 0<cn) (ha1 : 0<a1) (ha2 : 0<a2)
    (hsn : 0<sn) (htn : 0<tn) (_hhn : 0≤hn) (hL : 0<L)
    (hS : a1*cn*sn≤L) (hT : a2*cn*tn≤L)
    (hratio : K/(dn*(sn*tn*an)) *hn≤P) :
    hn≤L^2*an*dn/(K/P *a1*a2*cn^2) := by
  have hprod : sn*tn*(a1*a2*cn^2)≤L^2 := by
    have hh := mul_le_mul hS hT (by positivity : 0≤a2*cn*tn) hL.le
    linarith
  apply (le_div_iff₀ (by positivity)).mpr
  convert div_le_div_of_nonneg_right (show K*hn*(a1*a2*cn^2)≤P*dn*an*L^2 by
      have hh := mul_le_mul_of_nonneg_right (show K*hn≤P*(dn*(sn*tn*an)) by
          rw [div_mul_eq_mul_div] at hratio
          exact (div_le_iff₀ (by positivity)).mp hratio) (by positivity : 0≤a1*a2*cn^2)
      have hh' := mul_le_mul_of_nonneg_left hprod (by positivity : 0≤P*dn*an)
      nlinarith) hP.le using 1 <;> field_simp

theorem first_ratio_actual_row {ι } [DecidableEq ι]
    (p : ι→O) (hp : ∀ i,p i≠0) [∀ i,(Ideal.span {p i}).IsMaximal]
    (S N Q : Finset ι) (v₁ v₂) (ε₁ ε₂)
    (hv : ∀ i∈S,0<v₁ i+v₂ i)
    (hNQ : Disjoint N Q) (hNS : Disjoint N S) (hQS : Disjoint Q S)
    (common divisor) (f : Ideal O) (h : O)
    (K P L B F : ℝ) (hK : 0<K) (hP : 0<P) (hL : 0<L) (hB : 0<B) (hF : 0<F)
    (hb₁ : ‖eisEmbedding (primeProduct p S v₁)‖^2≤B)
    (hb₂ : ‖eisEmbedding (primeProduct p S v₂)‖^2≤B)
    (hf : (Ideal.absNorm f : ℝ)≤F)
    (hcol₁ : ‖eisEmbedding (aLabel p S ε₁)‖^2*primeProductNorm p common*primeProductNorm p N≤L)
    (hcol₂ : ‖eisEmbedding (aLabel p S ε₂)‖^2*primeProductNorm p common*primeProductNorm p Q≤L)
    (hratio : K/(primeProductNorm p divisor *
      primeProductNorm p (N∪Q ∪cubeActiveSupport S (fun i=>v₁ i+v₂ i) ε₁ ε₂)) *‖eisEmbedding h‖^2≤P) :
    ‖eisEmbedding (DescentWeightedCauchy.firstElementRowMap
      (dilationLabel p S (fun i=>v₁ i+v₂ i) ε₁ ε₂) (f,h))‖^2 ≤
    P*L^2*B^4*F^2*primeProductNorm p divisor /
      (K* primeProductNorm p common ^2*‖eisEmbedding (jLabel p S (fun i=>v₁ i+v₂ i) ε₁ ε₂)‖^2) := by
  let active := cubeActiveSupport S (fun i=>v₁ i+v₂ i) ε₁ ε₂
  let e := dilationLabel p S (fun i=>v₁ i+v₂ i) ε₁ ε₂
  let j := jLabel p S (fun i=>v₁ i+v₂ i) ε₁ ε₂
  let a1 := aLabel p S ε₁
  let a2 := aLabel p S ε₂
  have hactive : active ⊆ S := Finset.filter_subset _ _
  rw [show primeProductNorm p (N∪Q ∪active)= primeProductNorm p N*primeProductNorm p Q*primeProductNorm p active by
      rw [primeProductNorm_union p (N∪Q) active (Finset.disjoint_union_left.mpr
        ⟨hNS.mono_right hactive,hQS.mono_right hactive⟩),
        primeProductNorm_union p _ _ hNQ]] at hratio
  have hpos (v : ι→ℕ) : 0<‖eisEmbedding (primeProduct p S v)‖^2 :=
    SecondPassIntegration.elementNorm_pos _ (primeProduct_ne_zero p hp _ _)
  have hgen : ‖eisEmbedding (ConcretePrimeRowBridge.idealGenerator f)‖^2= Ideal.absNorm f := by
    rw [eisEmbedding_norm_sq_eq_absNorm_span,ConcretePrimeRowBridge.span_idealGenerator]
  rw [show ‖eisEmbedding (DescentWeightedCauchy.firstElementRowMap e (f,h))‖^2 = ‖eisEmbedding h‖^2* Ideal.absNorm f ^2*‖eisEmbedding e‖^2 by
      simp only [DescentWeightedCauchy.firstElementRowMap,map_mul,map_pow,norm_mul,norm_pow,mul_pow]
      grind]
  apply (first_row_numeric_bound (primeProductNorm p active) (‖eisEmbedding e‖^2)
        (‖eisEmbedding j‖^2) (‖eisEmbedding a1‖^2) (‖eisEmbedding a2‖^2)
        (primeProductNorm p common) (primeProductNorm p divisor) (‖eisEmbedding h‖^2)
        (Ideal.absNorm f) L (K/P) B F (primeProductNorm_pos p hp _).le (sq_nonneg _)
        (hpos _) (hpos _) (hpos _) (primeProductNorm_pos p hp _) (primeProductNorm_pos p hp _).le
        (sq_nonneg _) (Nat.cast_nonneg _) hL (div_pos hK hP) hB hF (by
            have h := element_norm_le_of_dvd (by
                apply mul_ne_zero (mul_ne_zero (primeProduct_ne_zero p hp _ _) (primeProduct_ne_zero p hp _ _))
                exact pow_ne_zero _ (mul_ne_zero (primeProduct_ne_zero p hp _ _) (primeProduct_ne_zero p hp _ _))) (show (∏ i∈cubeActiveSupport S (fun i => v₁ i+v₂ i) ε₁ ε₂,p i)* dilationLabel p S (fun i => v₁ i+v₂ i) ε₁ ε₂*jLabel p S (fun i => v₁ i+v₂ i) ε₁ ε₂ ∣ aLabel p S ε₁*aLabel p S ε₂*(primeProduct p S v₁*primeProduct p S v₂)^2 by
                    rw [firstActiveProduct_as_primeProduct,← primeProduct_add]
                    simp only [dilationLabel,jLabel,aLabel,primeProduct,← Finset.prod_pow,← Finset.prod_mul_distrib,← pow_mul,← pow_add]
                    apply Finset.prod_dvd_prod_of_dvd
                    intro i hi
                    apply pow_dvd_pow
                    simpa only [mul_comm] using local_first_conductor_bound _ _ _ _ (hv i hi))
            simp only [map_mul,map_pow,norm_mul,norm_pow,mul_pow] at h
            apply h.trans
            apply mul_le_mul_of_nonneg_left _ (mul_nonneg (sq_nonneg _) (sq_nonneg _))
            linarith [pow_le_pow_left₀ (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (mul_le_mul hb₁ hb₂ (sq_nonneg _) hB.le) 2]) (first_whole_frequency_numeric K P _
              _ _ _
              _ _ _
              _ L hK hP (primeProductNorm_pos p hp _) (primeProductNorm_pos p hp _)
              (primeProductNorm_pos p hp _) (hpos _) (hpos _) (primeProductNorm_pos p hp _)
              (primeProductNorm_pos p hp _) (sq_nonneg _) hL hcol₁ hcol₂ hratio) hf).trans_eq
  field_simp
  ring
