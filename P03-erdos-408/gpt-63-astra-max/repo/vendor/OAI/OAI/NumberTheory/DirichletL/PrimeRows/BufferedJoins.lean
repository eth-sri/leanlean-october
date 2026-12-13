module

public import OAI.NumberTheory.DirichletL.PrimeRows.BufferedHeightGrowth
public import OAI.NumberTheory.DirichletL.PrimeRows.SliceIntegral

@[expose] public noncomputable section

namespace OAI.SevenEighths.ProbeHighRowFamily

section
open scoped Classical
open MeasureTheory Set Complex HeckeFamily HeckeInverseAmplification ProbePhysical
open ProbeMellinBoundary
variable {ι : Type*} [Fintype ι]

variable {K : ℕ} (e : ℝ) (he : 0<e) (he' : e<1/1000) (S : HeckeIdeals)
  (hS : SourceExclusions S) (hmax : ∀P∈S,P.IsMaximal) (hfirst : FirstTail (4*e) S)
  (P : Fin K→PrimeIdeal) (hPS : ∀i,(P i).val∉S) (η : Character) (u : FreeRow) (hu : u.val≠1)
  (ψ : ι→Character) (W0 W1 : 𝒮ℂ) (a0 b0 a1 b1 : ℝ) (ha0 : 0<a0) (ha1 : 0<a1)
  (hW0 : Function.support W0⊆Icc a0 b0) (hW1 : Function.support W1⊆Icc a1 b1) (N : ℕ) (r : ℝ)
  (hr : (17/50:ℝ)≤r)
include he he' hfirst hu hr

lemma rowAmplitudeOnLines_buffered_height_uniform :
    ∃C : ℝ,0≤C ∧ ∀a B H : ℝ,∀i : ℕ,(51/100:ℝ)≤a → a≤1 → 2<B →
      H≤(3*i+2:ℕ)*B → detectorMaximum (sourceDetectorFamily S hS.prime η u ψ) (3*(i+1:ℕ)*B)<a+2*e →
      ∀σ∈Icc (a+16*e) 2,∀t : HeightSpace, |t.1.1|≤H →
      ‖rowAmplitudeOnLines S hS hmax P hPS η u σ (1-a-6*e) r t‖≤C*(3+|H|)^2*(3+|t.2|)^2 := by
  obtain ⟨C,hC,hbound⟩ := calibrated_physicalRow_buffered_height_growth e he he' S hS hfirst hmax _
    (contourTupleOutside S P hPS) η u hu ψ
  let A := (∏i,(elementNorm <| CompletedGauss.primaryGenerator (P i).val)^(r-1))*(elementNorm u.val)^(-r)
  have hA : 0≤A := by
    apply mul_nonneg
    · exact Finset.prod_nonneg fun i _=>Real.rpow_nonneg (by unfold elementNorm; positivity) _
    · exact Real.rpow_nonneg (by unfold elementNorm; positivity) _
  refine ⟨A*C,mul_nonneg hA hC,?_⟩
  intro a B H i ha haTop hB hH hbin σ hσ t ht
  have hn (i : Fin K) : ‖(elementNorm <| CompletedGauss.primaryGenerator (P i).val:ℂ)^(((r:ℂ)+t.1.2*I)-1)‖=
      (elementNorm <| CompletedGauss.primaryGenerator (P i).val)^(r-1) := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos <| elementNorm_pos _
      (supported_primeGenerator_prime (P i) <| outside_prime_supported S hS.bad (P i) <| hPS i).ne_zero]
    simp
  have hf : ‖frequencyWeight ((r:ℂ)+t.1.2*I) ⟨u.val,u.property.1⟩‖=(elementNorm u.val)^(-r) := by
    unfold frequencyWeight
    rw [Complex.norm_cpow_eq_rpow_re_of_pos <| elementNorm_pos _ u.property.1]
    simp
  have hh := hbound a B H i ha haTop hB hH hbin ((σ:ℂ)+t.1.1*I) ((((1-a-6*e):ℝ):ℂ)+t.2*I) ((r:ℂ)+t.1.2*I)
    (by simpa using hσ.1) (by simpa using hσ.2) (by simpa using ht) (by simp) <| by simpa using hr
  simp only [add_im,ofReal_im,mul_im,ofReal_re,I_im,I_re,mul_one,mul_zero,add_zero,zero_add] at hh
  unfold rowAmplitudeOnLines
  rw [norm_mul,norm_mul,norm_prod]
  simp_rw [hn,hf]
  exact (mul_le_mul_of_nonneg_left hh hA).trans_eq <| by ring

include ha0 ha1 hW0 hW1 in
theorem buffered_x_slice_arbitrary_decay :
    ∃C : ℝ,0≤C ∧ ∀X Y Z : ℝ,0<X → 0<Y → 0<Z → ∀a B H : ℝ,∀i : ℕ,(51/100:ℝ)≤a → a≤1 → 2<B →
      H≤(3*i+2:ℕ)*B → detectorMaximum (sourceDetectorFamily S hS.prime η u ψ) (3*(i+1:ℕ)*B)<a+2*e →
      ∀σ∈Icc (a+16*e) 2,∀tx : ℝ,|tx|=H →
      let F := fun q : ℝ×ℝ=>continuedRowOnLines S hS hmax P hPS η u W0 W1 X Y Z
        σ (1-a-6*e) r ((tx,q.1),q.2)
      Integrable F (volume.prod volume) ∧
        (∫q : ℝ×ℝ,‖F q‖ ∂volume.prod volume)≤
          C*(X^(1/2-r)*Z^(σ+r-1)*Y^(1-a-6*e-1))/height H^N := by
  obtain ⟨A,hA,hrow⟩ := rowAmplitudeOnLines_buffered_height_uniform e he he' S hS hmax hfirst P hPS η u hu ψ r hr
  obtain ⟨D,hD,hprofile⟩ := source_profile_arithmetic_slices W0 W1 a0 b0 a1 b1 ha0 ha1 hW0 hW1
    (51/100) 2 r r (-(1/100)) (1/2) (by linarith) 2 <| N+2
  refine ⟨81*A*D,by positivity,?_⟩
  intro X Y Z hX hY hZ a B H i ha haTop hB hH hbin σ hσ tx htx
  let G := fun q : ℝ×ℝ=>rowAmplitudeOnLines S hS hmax P hPS η u σ (1-a-6*e) r ((tx,q.1),q.2)
  have hG : Measurable G := rowAmplitudeOnLines_measurable S hS hmax P hPS η u σ (1-a-6*e) r |>.comp <| by fun_prop
  have hb (q : ℝ×ℝ) : ‖G q‖≤9*A*(3+|H|)^2*jointHeight tx q.1 q.2^2 := by
    have hh : 3+|q.2|≤3*jointHeight tx q.1 q.2 := by
      unfold jointHeight
      linarith [abs_nonneg tx,abs_nonneg q.1,abs_nonneg q.2]
    apply hrow a B H i ha haTop hB hH hbin σ hσ ((tx,q.1),q.2) htx.le |>.trans
    exact le_of_le_of_eq (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) hh 2) <| by positivity) <| by ring
  have ht := hprofile σ ⟨by linarith [hσ.1],hσ.2⟩ r ⟨le_rfl,le_rfl⟩ (1-a-6*e)
    ⟨by linarith,by linarith⟩ .s tx (9*A*(3+|H|)^2) (by positivity)
    X Y Z hX hY hZ G hG.aestronglyMeasurable hb
  have ht' : Integrable (fun q : ℝ×ℝ=>continuedRowOnLines S hS hmax P hPS η u W0 W1 X Y Z
        σ (1-a-6*e) r ((tx,q.1),q.2)) (volume.prod volume) ∧
      (∫q : ℝ×ℝ,‖continuedRowOnLines S hS hmax P hPS η u W0 W1 X Y Z
        σ (1-a-6*e) r ((tx,q.1),q.2)‖ ∂volume.prod volume)≤
        9*A*(3+|H|)^2*D*(X^(1/2-r)*Z^(σ+r-1)*Y^(1-a-6*e-1))/height tx^(N+2) := by
    simpa only [sliceMap,G,continuedRowOnLines_eq_amplitude] using ht
  refine ⟨ht'.1,ht'.2.trans ?_⟩
  have hheight : height tx=height H := by simp [height,htx,abs_of_nonneg <| htx ▸ abs_nonneg tx]
  have hpow : (3+|H|)^2≤9*height H^2 := by
    have hh : 3+|H|≤3*height H := by unfold height;linarith [abs_nonneg H]
    have hh' := pow_le_pow_left₀ (by positivity) hh 2
    norm_num [mul_pow] at hh'
    exact hh'
  have hden := height_pos H
  rw [hheight]
  calc
    _ ≤ 9*A*(9*height H^2)*D*(X^(1/2-r)*Z^(σ+r-1)*Y^(1-a-6*e-1))/height H^(N+2) := by
      gcongr
    _ = _ := by rw [pow_add];field_simp;ring

end

section
open scoped Classical
open MeasureTheory Set Complex HeckeFamily HeckeInverseAmplification ProbePhysical
open ProbeMellinBoundary

lemma continuedRow_horizontal_measurable {K : ℕ}
    (S : HeckeIdeals) (hS : SourceExclusions S) (hmax : ∀P∈S,P.IsMaximal)
    (P : Fin K→PrimeIdeal) (hPS : ∀i,(P i).val∉S) (η : Character) (u : FreeRow)
    (W0 W1 : 𝒮ℂ) (a1 b1 : ℝ) (ha1 : 0<a1)
    (hW1 : Function.support W1⊆Icc a1 b1)
    (X Y Z : ℝ) (hX : 0<X) (hY : 0<Y) (hZ : 0<Z) (tx υ r : ℝ) (hr : 0<r) :
    Measurable fun p : ℝ × ℝ × ℝ=>continuedRowOnLines S hS hmax P hPS η u W0 W1 X Y Z
      p.1 υ r ((tx,p.2.1),p.2.2) := by
  have hR : Continuous fun t : ℝ=>mellin (EisensteinSchwartzPoisson.paperRadialFourier W0) <| (r:ℂ)+t*I :=
    ProbeRadialMellin.radial_mellin_differentiable W0 |>.continuousOn.comp_continuous
      (by fun_prop) <| by intro t;simpa using hr
  have hW := CubicReflectionKernel.compact_source_mellin_differentiable W1 a1 b1 ha1 hW1 (W1.smooth ⊤) |>.continuous
  have hcoords : Continuous fun p : ℝ × ℝ × ℝ=>(((p.1:ℂ)+tx*I,(υ:ℂ)+p.2.2*I),(r:ℂ)+p.2.1*I) := by fun_prop
  have hscale := sourceScale_continuous X Y Z hX hY hZ |>.comp hcoords
  have hprof : Measurable fun p : ℝ × ℝ × ℝ=>profile W0 W1
      ((p.1:ℂ)+tx*I) ((υ:ℂ)+p.2.2*I) <| (r:ℂ)+p.2.1*I := by
    unfold profile
    apply Measurable.mul
    · apply Measurable.mul
      · fun_prop
      · exact hR.measurable.comp <| by fun_prop
    · fun_prop
  have hsource : Measurable fun p : ℝ × ℝ × ℝ=>sourceMellinWeight W0 W1 X Y Z
      ((p.1:ℂ)+tx*I) ((υ:ℂ)+p.2.2*I) <| (r:ℂ)+p.2.1*I := by
    simp_rw [sourceMellinWeight_eq_scale]
    exact hscale.measurable.mul hprof
  have hphysical := physicalCompensatedRow_measurable S hS _ (contourTupleOutside S P hPS) η u
    (fun p : ℝ × ℝ × ℝ=>(p.1:ℂ)+tx*I) ((υ:ℂ)+·.2.2*I)
    ((r:ℂ)+·.2.1*I) (by fun_prop) (by fun_prop) <| by fun_prop
  unfold continuedRowOnLines continuedPhysicalRowKernel
  apply Measurable.mul
  · apply Measurable.mul
    · fun_prop
    · unfold frequencyWeight
      apply measurable_const_cpow
      · exact Complex.ofReal_ne_zero.mpr (elementNorm_pos _ u.property.1).ne'
      · fun_prop
  fun_prop

lemma horizontal_integral_bound (F : ℝ→ℝ×ℝ→ℂ) (l r C : ℝ) (hlr : l≤r) (_hC : 0≤C)
    (hm : Measurable <| Function.uncurry F)
    (hi : ∀v∈Ioc l r,Integrable (F v) (volume.prod volume))
    (hb : ∀v∈Ioc l r,(∫q : ℝ×ℝ,‖F v q‖ ∂volume.prod volume)≤C) :
    Integrable (∫v : ℝ in l..r,F v ·) (volume.prod volume) ∧
      (∫q : ℝ×ℝ,‖∫v : ℝ in l..r,F v q‖ ∂volume.prod volume)≤(r-l)*C := by
  let μ := volume.restrict <| Ioc l r
  let ν : Measure (ℝ×ℝ) := volume.prod volume
  have hm' : AEStronglyMeasurable (Function.uncurry F) <| μ.prod ν := hm.aestronglyMeasurable
  have hnorm : Integrable (∫q,‖F · q‖ ∂ν) μ := by
    apply integrable_const C |>.mono' hm'.norm.integral_prod_right'
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
    rw [Real.norm_eq_abs,abs_of_nonneg <| integral_nonneg fun _=>norm_nonneg _]
    exact hb v hv
  have hprod : Integrable (Function.uncurry F) <| μ.prod ν := by
    apply integrable_prod_iff hm' |>.mpr
    refine ⟨?_,hnorm⟩
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
    exact hi v hv
  have hj := hprod.integral_prod_right
  simp only [intervalIntegral.integral_of_le hlr]
  refine ⟨hj,?_⟩
  exact le_trans
    (le_of_le_of_eq (integral_mono hj.norm hprod.integral_norm_prod_right
      fun q=>norm_integral_le_integral_norm _) <| integral_integral_swap hprod.norm.swap)
    <| le_of_le_of_eq
      (integral_mono_ae hnorm (integrable_const C) <| by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
      exact hb v hv)
      <| by
      rw [setIntegral_const,Real.volume_real_Ioc_of_le hlr,smul_eq_mul]

end
open scoped Classical
open MeasureTheory Set HeckeFamily HeckeInverseAmplification ProbePhysical ProbeMellinBoundary
variable {ι : Type*} [Fintype ι]

theorem buffered_horizontal_join_arbitrary_decay {K : ℕ}
    (e : ℝ) (he : 0<e) (he' : e<1/1000)
    (S : HeckeIdeals) (hS : SourceExclusions S) (hmax : ∀P∈S,P.IsMaximal)
    (hfirst : FirstTail (4*e) S) (P : Fin K→PrimeIdeal) (hPS : ∀i,(P i).val∉S)
    (η : Character) (u : FreeRow) (hu : u.val≠1) (ψ : ι→Character)
    (W0 W1 : 𝒮ℂ) (a0 b0 a1 b1 : ℝ) (ha0 : 0<a0) (ha1 : 0<a1)
    (hW0 : Function.support W0⊆Icc a0 b0) (hW1 : Function.support W1⊆Icc a1 b1)
    (N : ℕ) (r : ℝ) (hr : (17/50:ℝ)≤r) :
    ∃C : ℝ,0≤C ∧ ∀X Y Z : ℝ,0<X → 0<Y → 0<Z → ∀a B H : ℝ,∀i : ℕ,
      (51/100:ℝ)≤a → a≤1 → 2<B → H≤(3*i+2:ℕ)*B →
      detectorMaximum (sourceDetectorFamily S hS.prime η u ψ) (3*(i+1:ℕ)*B)<a+2*e →
      ∀tx : ℝ,|tx|=H →
      let F := fun q : ℝ×ℝ=>∫v : ℝ in (a+16*e)..2,
        continuedRowOnLines S hS hmax P hPS η u W0 W1 X Y Z v (1-a-6*e) r ((tx,q.1),q.2)
      Integrable F (volume.prod volume) ∧
        (∫q : ℝ×ℝ,‖F q‖ ∂volume.prod volume)≤
          C*(X^(1/2-r)*scaleBound Z (51/100+r-1) (2+r-1)*Y^(1-a-6*e-1))/height H^N := by
  obtain ⟨C,hC,hbound⟩ := buffered_x_slice_arbitrary_decay e he he' S hS hmax hfirst P hPS η u hu ψ
    W0 W1 a0 b0 a1 b1 ha0 ha1 hW0 hW1 N r hr
  refine ⟨2*C,by positivity,?_⟩
  intro X Y Z hX hY hZ a B H i ha haTop hB hH hbin tx htx
  let A := C*(X^(1/2-r)*scaleBound Z (51/100+r-1) (2+r-1)*Y^(1-a-6*e-1))/height H^N
  have hA : 0≤A := by dsimp [A];exact div_nonneg (mul_nonneg hC <| by unfold scaleBound;positivity) <| pow_nonneg (height_pos _).le _
  have hslice (v : ℝ) (hv : v∈Ioc (a+16*e) 2) :=
    hbound X Y Z hX hY hZ a B H i ha haTop hB hH hbin v ⟨hv.1.le,hv.2⟩ tx htx
  have hnorm (v : ℝ) (hv : v∈Ioc (a+16*e) 2) :
      (∫q : ℝ×ℝ,‖continuedRowOnLines S hS hmax P hPS η u W0 W1 X Y Z
        v (1-a-6*e) r ((tx,q.1),q.2)‖ ∂volume.prod volume)≤A := by
    apply hslice v hv |>.2.trans
    have hz := rpow_le_scaleBound hZ
      <| show v+r-1∈Icc (51/100+r-1) (2+r-1) by constructor <;> linarith [hv.1,hv.2]
    dsimp [A]
    gcongr
    exact pow_nonneg (height_pos H).le N
  obtain ⟨hi,hb⟩ := horizontal_integral_bound
    (fun v q=>continuedRowOnLines S hS hmax P hPS η u W0 W1 X Y Z v (1-a-6*e) r ((tx,q.1),q.2))
    (a+16*e) 2 A (by linarith) hA (continuedRow_horizontal_measurable S hS hmax P hPS η u W0 W1 a1 b1 ha1 hW1
      X Y Z hX hY hZ tx (1-a-6*e) r <| by linarith) (fun v hv=>hslice v hv |>.1) hnorm
  refine ⟨hi,hb.trans ?_⟩
  exact le_of_le_of_eq (mul_le_mul_of_nonneg_right (by linarith : 2-(a+16*e)≤2) hA) <| by ring

end OAI.SevenEighths.ProbeHighRowFamily
