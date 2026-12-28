module

public import OAI.NumberTheory.DirichletL.PrimeRows.NonprincipalShift
public import OAI.NumberTheory.DirichletL.Detector.PrincipalSplit

@[expose] public noncomputable section

namespace OAI

open MeasureTheory Set Complex

namespace SevenEighths.ProbeHighRowFamily

open HeckeFamily HeckeInverseAmplification ProbePhysical

local instance : Countable O := ActualEisensteinCubic.latticeCoordEquiv.injective.countable

local instance : MeasurableSpace FreeRow := ⊤

local instance : MeasurableSingletonClass FreeRow := ⟨fun _=>trivial⟩

def shiftedRowInner {K : ℕ} (S : Finset (Ideal O)) (hS : SourceExclusions S)
    (hmax : ∀P∈S,P.IsMaximal) (P : Fin K→PrimeIdeal) (hPS : ∀i,(P i).val∉S)
    (η : Character) (u : FreeRow) (W0 W1 : SchwartzMap ℝ ℂ) (X Y Z l : ℝ) (q : ℝ×ℝ) : ℂ :=
  ∫t : ℝ,continuedPhysicalRowKernel S hS hmax P hPS η u W0 W1 X Y Z
    ((3:ℂ)+q.1*I) ((l:ℂ)+t*I) ((2:ℂ)+q.2*I)

theorem rowIntegral_w_shift {K : ℕ}
    (eps : ℝ) (heps : 0<eps) (heps' : eps≤5/2)
    (S : Finset (Ideal O)) (hS : SourceExclusions S) (hfirst : FirstTail (eps/2) S)
    (hmax : ∀P∈S,P.IsMaximal) (P : Fin K→PrimeIdeal) (hP : Function.Injective P)
    (hPS : ∀i,(P i).val∉S) (η : Character) (u : FreeRow) (hu : u.val≠1)
    (W0 W1 : SchwartzMap ℝ ℂ) (a0 b0 a1 b1 : ℝ) (ha0 : 0<a0) (ha1 : 0<a1)
    (hW0 : Function.support W0⊆Icc a0 b0) (hW1 : Function.support W1⊆Icc a1 b1)
    (X Y Z : ℝ) (hX : 0<X) (hY : 0<Y) (hZ : 0<Z) (l : ℝ) (hl : (1/2:ℝ)≤l) (hl3 : l≤3) :
    Integrable (shiftedRowInner S hS hmax P hPS η u W0 W1 X Y Z l) (volume.prod volume) ∧
    rowIntegral η S (calibrationForSet S hmax)
      (fun i=>CompletedGauss.primaryGenerator (P i).val) W0 W1 X Y Z u=
      ((1/(2*Real.pi):ℝ):ℂ)^3*
        ∫q : ℝ×ℝ,shiftedRowInner S hS hmax P hPS η u W0 W1 X Y Z l q ∂ volume.prod volume := by
  let p : Fin K→O := fun i=>CompletedGauss.primaryGenerator (P i).val
  let e : FreeRow→NonzeroFrequency := fun u=>⟨u.val,u.property.1⟩
  have hi := (Measure.ae_count_iff.mp (compensatedRows_counting_product_integrable e (fun a b h=>Subtype.ext (congrArg (fun v=>v.val) h)) η S (calibrationForSet S hmax) p (fun i=>(supported_primeGenerator_prime (P i)
            (outside_prime_supported S hS.bad (P i) (hPS i))).ne_zero)
        W0 W1 a0 b0 a1 b1 ha0 ha1 hW0 hW1 X Y Z hX hY hZ).prod_right_ae) u
  have heq (q : ℝ×ℝ) :
      ∫t : ℝ,compensatedRowOnLines η S (calibrationForSet S hmax) p W0 W1 X Y Z (e u) (q,t) =
        shiftedRowInner S hS hmax P hPS η u W0 W1 X Y Z l q := by
    unfold shiftedRowInner
    rw [show ∫t : ℝ,continuedPhysicalRowKernel S hS hmax P hPS η u W0 W1 X Y Z (3+q.1*I) ((l:ℂ)+t*I) (2+q.2*I) = ∫t : ℝ,continuedPhysicalRowKernel S hS hmax P hPS η u W0 W1 X Y Z (3+q.1*I) ((3:ℂ)+t*I) (2+q.2*I) by
        have hx : (7/8:ℝ)≤(3+q.1*I).re := (by norm_num)
        have hz : (17/50:ℝ)≤(2+q.2*I).re := (by norm_num)
        have hxw : 1+eps≤(3+q.1*I).re+1/2 := (by norm_num;linarith)
        obtain ⟨C,hC,hbound⟩ := show ∃C : ℝ,0<C ∧ ∀v : ℝ,(1/2:ℝ)≤v → ∀t : ℝ, ‖star ((calibrationForSet S hmax).residueMonoid u.val)* physicalCompensatedRow S hS (Finset.univ.image P) (OAI.SevenEighths.ProbeHighRowFamily.tupleOutside S P hPS) η u (3+q.1*I) ((v:ℂ)+t*I) (2+q.2*I)‖≤ C*OAI.SevenEighths.ProbeMellinBoundary.height t^2 by
            obtain ⟨C,hC,hbound⟩ := calibrated_physicalRow_w_growth (eps/2) S hS hfirst hmax _
              (OAI.SevenEighths.ProbeHighRowFamily.tupleOutside S P hPS) η u hu (3+q.1*I) (2+q.2*I) hx hz (by linarith)
            refine ⟨9*C,by positivity,?_⟩
            intro v hv t
            have hb := hbound ((v:ℂ)+t*I) (by simpa using hv)
            simp only [add_im,ofReal_im,mul_im,ofReal_re,I_im,mul_one,I_re,mul_zero,add_zero,zero_add] at hb
            apply hb.trans
            have h3 : (3+|t|)^2≤9* OAI.SevenEighths.ProbeMellinBoundary.height t ^2 := by
              unfold OAI.SevenEighths.ProbeMellinBoundary.height
              nlinarith [abs_nonneg t]
            nlinarith
        exact nonprincipal_w_integral_eq_of_polynomial eps heps S hS hfirst hmax P hPS η u hu
          W0 W1 a1 b1 ha1 hW1 X Y Z hY (3+q.1*I) (2+q.2*I) l 3 C 2 hC.le hl3 (by linarith) (by linarith)
          hz (by linarith) (fun v hv t=>hbound v (hl.trans hv.1) t)]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall (fun t=>(show continuedPhysicalRowKernel S hS hmax P hPS η u W0 W1 X Y Z ((3:ℂ)+(q,t).1.1*I) ((3:ℂ)+(q,t).2*I) ((2:ℂ)+(q,t).1.2*I)= compensatedRowOnLines η S (calibrationForSet S hmax) (fun i=>CompletedGauss.primaryGenerator (P i).val) W0 W1 X Y Z ⟨u.val,u.property.1⟩ (q,t) by
        unfold continuedPhysicalRowKernel physicalCompensatedRow compensatedRowOnLines
        rw [continuedCompensatedRow_eq_indexed S hS P hP hPS η u _ _ _
          (by norm_num) (by norm_num) (by norm_num)]
        ring).symm)
  refine ⟨hi.integral_prod_left.congr (Filter.Eventually.of_forall heq),?_⟩
  · unfold rowIntegral
    rw [integral_prod _ hi]
    grind
