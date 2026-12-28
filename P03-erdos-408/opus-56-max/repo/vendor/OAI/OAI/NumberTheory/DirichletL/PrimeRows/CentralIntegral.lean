module

public import OAI.NumberTheory.DirichletL.PrimeRows.BufferedTransport
public import OAI.NumberTheory.DirichletL.PrimeRows.BufferedJoins
public import OAI.NumberTheory.DirichletL.PrimeRows.OriginalHeightTail

public section

namespace OAI

open MeasureTheory Set Complex

namespace SevenEighths.ProbeHighRowFamily

open HeckeFamily HeckeInverseAmplification ProbePhysical ProbeMellinBoundary

section
variable (f : HeightSpace→ℂ) (H : ℝ) (hH : 0≤H) (hf : IntegrableOn f {t : HeightSpace | |t.1.1|≤H} heightMeasure)
include hH hf

lemma height_slab_partial_integrable :
    Integrable (fun q =>∫x : ℝ in -H..H,f ((x,q.1),q.2)) (volume.prod volume) := by
  let E : Set HeightSpace := {t | |t.1.1|≤H}
  have hr : Integrable (fun p=>(E.indicator f) ((p.1,p.2.1),p.2.2))
      (volume.prod (volume.prod volume)) := ((measurePreserving_prodAssoc (volume : Measure ℝ) (volume : Measure ℝ) (volume : Measure ℝ)).symm MeasurableEquiv.prodAssoc).integrable_comp_of_integrable ((integrable_indicator_iff (measurableSet_le (by fun_prop) measurable_const)).mpr hf)
  have hj := hr.integral_prod_right
  have heq : (fun q : ℝ×ℝ=>∫x : ℝ,(E.indicator f) ((x,q.1),q.2))=
      fun q : ℝ×ℝ=>∫x : ℝ in -H..H,f ((x,q.1),q.2) := by
    funext q
    have hfun : (fun x=>(E.indicator f) ((x,q.1),q.2))=
        (Icc (-H) H).indicator (fun x=>f ((x,q.1),q.2)) := by
      funext x
      simp only [Set.indicator_apply,E,Set.mem_ofPred_eq,Set.mem_Icc,abs_le]
    rw [hfun,integral_indicator measurableSet_Icc,integral_Icc_eq_integral_Ioc,
      intervalIntegral.integral_of_le (by linarith)]
  grind

lemma height_slab_integral_pair :
    ∫p : HeightSpace in {t : HeightSpace | |t.1.1|≤H},f p ∂heightMeasure =
      ∫q : ℝ×ℝ,(∫x : ℝ in -H..H,f ((x,q.1),q.2)) ∂volume.prod volume := by
  rw [show ∫p : HeightSpace in {t : HeightSpace | |t.1.1|≤H},f p ∂heightMeasure = ∫w : ℝ,∫z : ℝ,∫x : ℝ in -H..H,f ((x,z),w) by
      let E : Set HeightSpace := {t | |t.1.1|≤H}
      have hE : MeasurableSet E := measurableSet_le (by fun_prop) measurable_const
      have hi := (integrable_indicator_iff hE).mpr hf
      rw [←integral_indicator hE,integral_prod_symm _ hi]
      apply integral_congr_ae
      filter_upwards [hi.prod_left_ae] with w hw
      rw [integral_prod_symm _ hw]
      apply integral_congr_ae
      apply Filter.Eventually.of_forall
      intro z
      dsimp only
      rw [show (fun x : ℝ=>(E.indicator f) ((x,z),w))=(Icc (-H) H).indicator (fun x=>f ((x,z),w)) by
          funext x
          simp only [Set.indicator_apply,E,Set.mem_ofPred_eq,Set.mem_Icc,abs_le],integral_indicator measurableSet_Icc,integral_Icc_eq_integral_Ioc,
        intervalIntegral.integral_of_le (by linarith)]]
  exact (integral_prod_symm _ (height_slab_partial_integrable f H hH hf)).symm

end

variable {ι : Type*} [Fintype ι]

theorem rowIntegral_central_decomposition {K : ℕ}
    (e a B H : ℝ) (i : ℕ) (he : 0<e) (he' : e<1/1000)
    (ha : (51/100:ℝ)≤a) (haTop : a≤1) (hB : 2<B) (hH0 : 0≤H) (hH : H≤(3*i+2:ℕ)*B)
    (S : Finset (Ideal O)) (hS : SourceExclusions S) (hmax : ∀P∈S,P.IsMaximal)
    (hfirst : FirstTail (4*e) S) (P : Fin K→PrimeIdeal) (hP : Function.Injective P)
    (hPS : ∀j,(P j).val∉S) (η : Character) (u : FreeRow) (hu : u.val≠1) (ψ : ι→Character)
    (hbin : detectorMaximum (sourceDetectorFamily S hS.prime η u ψ) (3*(i+1:ℕ)*B)<a+2*e)
    (W0 W1 : SchwartzMap ℝ ℂ) (a0 b0 a1 b1 : ℝ) (ha0 : 0<a0) (ha1 : 0<a1)
    (hW0 : Function.support W0⊆Icc a0 b0) (hW1 : Function.support W1⊆Icc a1 b1)
    (X Y Z : ℝ) (hX : 0<X) (hY : 0<Y) (hZ : 0<Z) :
    let k := fun σ p=>continuedRowOnLines S hS hmax P hPS η u W0 W1 X Y Z σ (1-a-6*e) (17/50) p
    let E : Set HeightSpace := {t | |t.1.1|≤H}
    IntegrableOn (k (a+16*e)) E heightMeasure ∧
    rowIntegral η S (calibrationForSet S hmax)
      (fun j=>CompletedGauss.primaryGenerator (P j).val) W0 W1 X Y Z u=
      ((1/(2*Real.pi):ℝ):ℂ)^3 *
        (∫p : HeightSpace in E,k (a+16*e) p ∂heightMeasure +
          I*(∫q : ℝ×ℝ,(∫v : ℝ in (a+16*e)..2,k v ((-H,q.1),q.2)) ∂volume.prod volume -
            ∫q : ℝ×ℝ,(∫v : ℝ in (a+16*e)..2,k v ((H,q.1),q.2)) ∂volume.prod volume)+
          ∫p : HeightSpace in Eᶜ,k 2 p ∂heightMeasure) := by
  dsimp only
  let k := fun σ p=>continuedRowOnLines S hS hmax P hPS η u W0 W1 X Y Z σ (1-a-6*e) (17/50) p
  let E : Set HeightSpace := {t | |t.1.1|≤H}
  have hE : MeasurableSet E := measurableSet_le (by fun_prop) measurable_const
  obtain ⟨hi,hrow⟩ := rowIntegral_central_start a e ha haTop he he' S hS hmax hfirst P hP hPS η u hu
    W0 W1 a0 b0 a1 b1 ha0 ha1 hW0 hW1 X Y Z hX hY hZ
  have hleft := continuedPhysicalRowKernel_buffered_integrable e a B H i he he' ha haTop hB hH
    S hS hmax hfirst P hPS η u hu ψ hbin W0 W1 a0 b0 a1 b1 ha0 ha1 hW0 hW1
    X Y Z hX hY hZ (a+16*e) (17/50) le_rfl (by linarith) le_rfl
  obtain ⟨C,hC,hjoins⟩ := buffered_horizontal_join_arbitrary_decay e he he' S hS hmax hfirst P hPS η u hu ψ
    W0 W1 a0 b0 a1 b1 ha0 ha1 hW0 hW1 0 (17/50) le_rfl
  have hJ (tx : ℝ) (htx : |tx|=H) :
      Integrable (fun q=>∫v : ℝ in (a+16*e)..2,k v ((tx,q.1),q.2)) (volume.prod volume) :=
    (hjoins X Y Z hX hY hZ a B H i ha haTop hB hH hbin tx htx).1
  have hm := hJ (-H) (by rw [abs_neg,abs_of_nonneg hH0])
  have hp := hJ H (abs_of_nonneg hH0)
  refine ⟨hleft,?_⟩
  rw [hrow,←integral_add_compl hE hi]
  congr 2
  rw [height_slab_integral_pair _ H hH0 hi.integrableOn,
    height_slab_integral_pair _ H hH0 hleft, show (fun q : ℝ×ℝ=>∫tx : ℝ in -H..H,k 2 ((tx,q.1),q.2))= fun q : ℝ×ℝ=>(∫tx : ℝ in -H..H,k (a+16*e) ((tx,q.1),q.2))+ I*((∫v : ℝ in (a+16*e)..2,k v ((-H,q.1),q.2))- ∫v : ℝ in (a+16*e)..2,k v ((H,q.1),q.2)) by
      funext q
      simpa only [k,continuedRowOnLines,Complex.ofReal_div,Complex.ofReal_ofNat,Complex.ofReal_neg] using
        by
            have hw : ((1-a-6*e :ℝ)+q.2*I).re=1-a-6*e := (by simp)
            have hz : (17/50:ℝ)≤((17/50:ℂ)+q.1*I).re := (by norm_num)
            have hr : a+16*e≤2 := (by linarith)
            have hHT : H≤3*(i+1:ℕ)*B := (by
                  apply hH.trans
                  exact mul_le_mul_of_nonneg_right (by exact_mod_cast by omega) (by linarith))
            apply buffered_x_rectangle (8*e) (by positivity) S hS
              (by grind) hmax P hPS η u W0 W1 X Y Z hZ ((1-a-6*e :ℝ)+q.2*I) ((17/50:ℂ)+q.1*I) (a+16*e) 2 H
              (by linarith) (by linarith) (by linarith) hz (by linarith) (by linarith)
            intro x hx hpole
            have hxr : a+16*e≤x.re := by simpa only [min_eq_left hr] using hx.1.1
            have hxi : |x.im|≤H := by
              apply abs_le.mpr
              simpa only [uIcc_of_le (by linarith : -H≤H),Set.mem_preimage,Set.mem_Icc] using hx.2
            grind [source_bin_denominator_nonzero]]
  dsimp only [k] at hm hp ⊢
  have hsplit := integral_add (height_slab_partial_integrable _ H hH0 hleft) ((hm.sub hp).const_mul I)
  simp only [Pi.sub_apply] at hsplit
  rw [hsplit,integral_const_mul]
  congr 1
  exact congrArg (fun z=>I*z) (integral_sub hm hp)
