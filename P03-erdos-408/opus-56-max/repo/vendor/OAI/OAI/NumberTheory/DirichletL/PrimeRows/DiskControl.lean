module

public import OAI.NumberTheory.DirichletL.PrimeRows.DetectorBins
public import OAI.NumberTheory.DirichletL.Hecke.DyadicControl

public section

namespace OAI

open Metric

open scoped Classical

namespace SevenEighths.ProbeHighRowFamily

open HeckeFamily HeckeLogarithmicInput HeckeLogarithmic HeckeFiniteDeletion HeckeDeletionBounds HeckeReciprocalGrowth

section
variable (χ : Character)

lemma poleRemoved_eq_regularizedL {s } (hs : 0<s.re) :
    HeckeOrigin.poleRemoved χ s=HeckeReciprocal.regularizedL χ s := by
  by_cases h1 : s=1
  · subst s;exact HeckeOrigin.poleRemoved_one χ
  · have h0 : s≠0 := by intro h;simp [h] at hs
    rw [HeckeOrigin.poleRemoved_eq χ h0 h1,HeckeReciprocal.regularizedL_eq χ h0 h1]

lemma regular_eq_of_mask (ψ)
    (hmask : ∀ I, idealCoeff χ I=if IsCoprime I χ.modulus then idealCoeff ψ I else 0)
    {s } (hs : 0<s.re) : regular χ s=regular ψ s*factors χ.modulus ψ s := by
  by_cases hχ : χ.residue=1
  · simp only [regular,ite_eq_left hχ,ite_eq_left ((principal_iff_of_mask χ ψ hmask).mp hχ),HeckePrincipalStrip.sourceNormalized,
      poleRemoved_eq_regularizedL χ hs,poleRemoved_eq_regularizedL ψ hs]
    rw [regularizedL_eq_of_mask χ ψ hmask hs]
    ring
  · rw [regular_eq_nonprincipal χ hχ,regular_eq_nonprincipal ψ (fun h=>hχ ((principal_iff_of_mask χ ψ hmask).mpr h))]
    exact LFunction_eq_of_mask_nonprincipal χ ψ hmask hχ hs

lemma regular_eq_detector (s) :
    regular χ s=if χ.residue=1 then detectorEntire χ s/(s+1) else detectorEntire χ s := by
  by_cases hχ : χ.residue=1
  · simp [regular,detectorEntire,HeckePrincipalStrip.sourceNormalized,hχ]
  · simp [regular,detectorEntire_eq_nonprincipal χ hχ,hχ]

end

variable (e ε : ℝ) (he : 0<e) (he' : e<1/1000) (hε : 0<ε)
include he he' hε

theorem buffered_regular_control :
    ∃C : ℝ,0<C ∧ ∀ {ι : Type*} [Fintype ι] (χ : ι→Character)
      (T a : ℝ) (i : ℕ),2<T → 51/100 ≤a → a≤1 →
      detectorMaximum χ (3*(i+1:ℕ)*T)<a+2*e →
      ∀j t,|t|≤(3*i+2:ℕ)*T →
      ∀z∈closedBall (2 +t*Complex.I) (2-a-6*e),
        ‖regular (χ j) z‖+‖HeckeReciprocal.reciprocal (χ j) z‖≤
          C* presentationComplexity (χ j) t ^ε := by
  obtain ⟨C,hC,hbound⟩ := show ∃ C : ℝ, 0<C ∧ ∀ (χ : Character), ∀ a t : ℝ, 1/2≤a → a≤1 → (∀ z ∈ ball ((2 : ℂ)+t*Complex.I) (2-a-2*e), regular χ z ≠ 0) → ∀ z ∈ closedBall ((2 : ℂ)+t*Complex.I) (2-a-6*e), ‖regular χ z‖ + ‖HeckeReciprocal.reciprocal χ z‖ ≤ C* presentationComplexity χ t ^ε by
      obtain ⟨Dp,B,hDp,_,hprimitive⟩ := HeckeLogarithmicActual.disk_control e ε he he' hε
      obtain ⟨Cd,hCd,hdelete⟩ := factors_radical_subpower_bound (1/2) ε (by norm_num) hε
      refine ⟨Dp*Cd,mul_pos hDp hCd,?_⟩
      intro χ a t ha ha' hzero z hz
      obtain ⟨ψ,_,hp,hn,hmask⟩ := exists_primitive_character χ
      have hzeroψ : ∀ w ∈ ball ((2 : ℂ)+t*Complex.I) (2-a-2*e), regular ψ w ≠ 0 := by
        intro w hw
        intro hh
        apply hzero w hw
        rw [regular_eq_of_mask χ ψ hmask (by
            linarith [LogarithmicControl.disk_re_gt hw]), hh, zero_mul]
      have hbound := (hprimitive ψ hp a t ha ha' hzeroψ).1 z hz
      have hz2 : z ∈ ball ((2 : ℂ)+t*Complex.I) (2-a-2*e) :=
        closedBall_subset_ball (by linarith) hz
      have hzre : 1/2 ≤ z.re := by
        linarith [LogarithmicControl.disk_re_gt hz2]
      have hzpos : 0 < z.re := by linarith
      have hdel := hdelete χ.modulus ψ z hzre
      have hL : regular χ z = regular ψ z*factors χ.modulus ψ z :=
        regular_eq_of_mask χ ψ hmask hzpos
      have hR : HeckeReciprocal.reciprocal χ z =
          HeckeReciprocal.reciprocal ψ z*(factors χ.modulus ψ z)⁻¹ :=
        HeckeDeletionReciprocal.reciprocal_eq_of_mask χ ψ hmask hzpos
      have hdel1 : ‖factors χ.modulus ψ z‖ ≤ Cd*((radical χ.modulus).absNorm : ℝ)^ε := by
        linarith [norm_nonneg ((factors χ.modulus ψ z)⁻¹)]
      have hdel2 : ‖(factors χ.modulus ψ z)⁻¹‖ ≤ Cd*((radical χ.modulus).absNorm : ℝ)^ε := by
        linarith [norm_nonneg (factors χ.modulus ψ z)]
      have hc0 := (Real.exp_pos 1).le.trans (complexity_ge_exp ψ t)
      have hr0 : 0 ≤ ((radical χ.modulus).absNorm : ℝ) := by positivity
      rw [hL,hR,norm_mul,norm_mul]
      calc
        _ ≤ (‖regular ψ z‖+‖(regular ψ z)⁻¹‖)*
            (Cd*((radical χ.modulus).absNorm : ℝ)^ε) := by
          nlinarith [mul_le_mul_of_nonneg_left hdel1 (norm_nonneg (regular ψ z)), mul_le_mul (show ‖HeckeReciprocal.reciprocal ψ z‖≤‖(regular ψ z)⁻¹‖ by
              have h0 : z≠0 := by intro h;simp [h] at hzpos
              by_cases hχ : ψ.residue=1
              · by_cases h1 : z=1
                · subst z
                  rw [HeckeReciprocal.reciprocal_principal_one ψ hχ,norm_zero]
                  exact norm_nonneg _
                have hp : z+1≠0 := by
                  intro h
                  have hr := congrArg Complex.re h
                  simp only [Complex.add_re,Complex.one_re,Complex.zero_re] at hr
                  linarith
                have hL : LFunction ψ z≠0 := by
                  intro h
                  apply hzeroψ z hz2
                  simp [regular,hχ,HeckePrincipalStrip.sourceNormalized,HeckeOrigin.poleRemoved_eq ψ h0 h1,h]
                have heq : HeckeReciprocal.reciprocal ψ z= (z-1)/(z+1) *(regular ψ z)⁻¹ := by
                  rw [HeckeReciprocal.reciprocal_eq_inv ψ h0 h1]
                  simp only [regular,ite_eq_left hχ,HeckePrincipalStrip.sourceNormalized,HeckeOrigin.poleRemoved_eq ψ h0 h1]
                  field_simp
                rw [heq,norm_mul]
                apply mul_le_of_le_one_left (norm_nonneg _)
                rw [norm_div]
                exact (div_le_one (norm_pos_iff.mpr hp)).mpr (principal_regular_factor_bound hzpos.le)
              · simp only [HeckeReciprocal.reciprocal,regular,ite_eq_right hχ,le_refl]) hdel2 (norm_nonneg _) (norm_nonneg _)]
        _ ≤ Dp* complexity ψ t ^ε *(Cd*((radical χ.modulus).absNorm : ℝ)^ε) :=
          mul_le_mul_of_nonneg_right hbound (by positivity)
        _ = Dp*Cd *(((radical χ.modulus).absNorm : ℝ)*complexity ψ t)^ε := by
          rw [Real.mul_rpow hr0 hc0]
          ring
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (mul_nonneg hr0 hc0) (mul_le_mul_of_nonneg_left (by
              unfold complexity
              gcongr) hr0) hε.le)
          (mul_pos hDp hCd).le
  refine ⟨C,hC,?_⟩
  intro ι _ χ T a i hT ha ha1 hmax j t ht z hz
  apply hbound (χ j) a t (by linarith) ha1 _ z hz
  intro w hw
  have hs : 0<w.re := (by
        linarith [LogarithmicControl.disk_re_gt hw])
  have hz := (detectorEntire_nonzero_on_buffered_disk χ T a e i hT ha he hmax j t ht (ball_subset_closedBall hw))
  rw [regular_eq_detector]
  split_ifs
  · apply div_ne_zero hz
    intro h
    have hr := congrArg Complex.re h
    simp only [Complex.add_re,Complex.one_re,Complex.zero_re] at hr
    linarith
  · exact hz

theorem buffered_rectangle_reciprocal_bound :
    ∃C : ℝ,0<C ∧ ∀ {ι : Type*} [Fintype ι] (χ : ι→Character)
      (T a H : ℝ) (i : ℕ),2<T → 51/100 ≤a → a≤1 →
      H≤(3*i+2:ℕ)*T → detectorMaximum χ (3*(i+1:ℕ)*T)<a+2*e →
      ∀j z,a+16*e≤z.re → z.re≤2 → |z.im|≤H →
        ‖HeckeReciprocal.reciprocal (χ j) z‖≤C* presentationComplexity (χ j) H ^ε := by
  obtain ⟨C,hC,hbound⟩ := buffered_regular_control e ε he he' hε
  refine ⟨C,hC,?_⟩
  intro ι _ χ T a H i hT ha ha1 hHT hmax j z hzl hzr hzi
  have hb := hbound χ T a i hT ha ha1 hmax j z.im (hzi.trans hHT) z (by
      rw [mem_closedBall,dist_eq_norm]
      rw [show z-((2:ℂ)+z.im*Complex.I)=((z.re-2:ℝ):ℂ) by apply Complex.ext <;> simp,Complex.norm_real,Real.norm_eq_abs,abs_of_nonpos (by linarith)]
      linarith)
  have hc : presentationComplexity (χ j) z.im≤presentationComplexity (χ j) H := by
    unfold presentationComplexity complexity
    rw [abs_of_nonneg (show 0≤H by grind)]
    gcongr
  have hnonneg : 0≤presentationComplexity (χ j) z.im := by
    unfold presentationComplexity complexity
    positivity
  apply (le_trans (le_add_of_nonneg_left (norm_nonneg _)) hb).trans
  gcongr
