module

public import OAI.NumberTheory.DirichletL.PrimeRows.NonprincipalContour
public import OAI.NumberTheory.DirichletL.PrimeRows.WGrowth
public import OAI.NumberTheory.DirichletL.Detector.PrincipalSplit

@[expose] public noncomputable section

namespace OAI.SevenEighths.ProbeHighRowFamily
open scoped Classical Topology
open Set Complex HeckeFamily HeckeInverseAmplification ProbePhysical ProbeMellinBoundary

section
variable {K : ℕ}

def rowKernelScalar (P : Fin K→PrimeIdeal) (u : FreeRow)
    (W0 : 𝒮ℂ) (X Z : ℝ) (x z : ℂ) : ℂ :=
  (X:ℂ)^(1/2-z)*(Z:ℂ)^(x+z-1)*Complex.exp ((x+z-1)^2)*
    mellin (EisensteinSchwartzPoisson.paperRadialFourier W0) z*
    (∏i,(elementNorm <| CompletedGauss.primaryGenerator (P i).val:ℂ)^(z-1))*
    frequencyWeight z ⟨u.val,u.property.1⟩

section
variable (S : HeckeIdeals) (hS : SourceExclusions S) (hmax : ∀P∈S,P.IsMaximal)
  (P : Fin K→PrimeIdeal) (hPS : ∀i,(P i).val∉S) (η : Character) (u : FreeRow)
  (W0 W1 : 𝒮ℂ)

lemma continuedPhysicalRowKernel_w_factor (X Y Z : ℝ) (x w z : ℂ) :
    continuedPhysicalRowKernel S hS hmax P hPS η u W0 W1 X Y Z x w z=
      rowKernelScalar P u W0 X Z x z*(Y:ℂ)^(w-1)*mellin W1 w*
        (star (calibrationForSet S hmax |>.residueMonoid u.val)*
          physicalCompensatedRow S hS (Finset.univ.image P) (contourTupleOutside S P hPS) η u x w z) := by
  unfold continuedPhysicalRowKernel rowKernelScalar sourceMellinWeight
  ring

theorem continuedPhysicalRowKernel_cauchy (a b : ℝ) (ha : 0<a) (hW : Function.support W1⊆Icc a b)
    (X Y Z : ℝ) (hY : 0<Y) (x z : ℂ) (l r C : ℝ) (N : ℕ) (hC : 0≤C)
    (hpoly : ∀v∈Icc l r,∀t : ℝ,
      ‖star (calibrationForSet S hmax |>.residueMonoid u.val)*
        physicalCompensatedRow S hS (Finset.univ.image P) (contourTupleOutside S P hPS) η u x ((v:ℂ)+t*I) z‖≤
          C*height t^N) :
    ∃B : ℝ,0≤B ∧ ∀v∈Icc l r,∀t : ℝ,
      ‖continuedPhysicalRowKernel S hS hmax P hPS η u W0 W1 X Y Z x ((v:ℂ)+t*I) z‖≤B*cauchy t := by
  obtain ⟨D,hD,hm⟩ := CubicReflectionKernel.compact_source_mellin_strip_decay W1 a b ha hW
    (W1.smooth ⊤) l r <| N+2
  have hscale := scaleBound_pos Y (l-1) (r-1) |>.le
  let A := ‖rowKernelScalar P u W0 X Z x z‖*scaleBound Y (l-1) (r-1)*C
  refine ⟨A*D,by positivity,?_⟩
  intro v hv t
  have hYbd := cpow_le_scaleBound hY ((v:ℂ)+t*I-1)
    <| show ((v:ℂ)+t*I-1).re∈Icc (l-1) (r-1) by simpa using hv
  have hm' : height t^2*(height t^N*‖mellin W1 <| (v:ℂ)+t*I‖)≤D := by
    simpa [height,pow_add,mul_assoc,mul_comm,mul_left_comm] using hm v hv t
  have hmc :=
    CubicReflectionKernel.weighted_two_to_cauchy
      (mul_nonneg (pow_nonneg (height_pos t).le N) <| norm_nonneg _) t hm'
  rw [continuedPhysicalRowKernel_w_factor,norm_mul,norm_mul,norm_mul]
  calc
    _ ≤ ‖rowKernelScalar P u W0 X Z x z‖*scaleBound Y (l-1) (r-1)*
        ‖mellin W1 <| (v:ℂ)+t*I‖*(C*height t^N) := by
      apply mul_le_mul _ (hpoly v hv t) (norm_nonneg _) <| by positivity
      gcongr
    _ = A*(height t^N*‖mellin W1 <| (v:ℂ)+t*I‖) := by dsimp [A]; ring
    _ ≤ A*(D*cauchy t) := mul_le_mul_of_nonneg_left hmc <| by positivity
    _ = _ := by ring

end

variable (eps : ℝ) (heps : 0<eps) (S : HeckeIdeals) (hS : SourceExclusions S)
  (hfirst : FirstTail (eps/2) S) (hmax : ∀P∈S,P.IsMaximal) (P : Fin K→PrimeIdeal)
  (hPS : ∀i,(P i).val∉S) (η : Character) (u : FreeRow) (hu : u.val≠1)
include heps hfirst hu

theorem nonprincipal_w_integral_eq_of_polynomial
    (W0 W1 : 𝒮ℂ) (a b : ℝ) (ha : 0<a) (hW : Function.support W1⊆Icc a b)
    (X Y Z : ℝ) (hY : 0<Y) (x z : ℂ) (l r C : ℝ) (N : ℕ) (hC : 0≤C)
    (hlr : l≤r) (hx : (51/100:ℝ)≤x.re) (hl : -(1/100:ℝ)≤l)
    (hz : (17/50:ℝ)≤z.re) (hxl : 1+eps≤x.re+l)
    (hpoly : ∀v∈Icc l r,∀t : ℝ,
      ‖star (calibrationForSet S hmax |>.residueMonoid u.val)*
        physicalCompensatedRow S hS (Finset.univ.image P) (contourTupleOutside S P hPS) η u x ((v:ℂ)+t*I) z‖≤
          C*height t^N) :
    (∫t : ℝ,continuedPhysicalRowKernel S hS hmax P hPS η u W0 W1 X Y Z x ((l:ℂ)+t*I) z)=
      ∫t : ℝ,continuedPhysicalRowKernel S hS hmax P hPS η u W0 W1 X Y Z x ((r:ℂ)+t*I) z := by
  obtain ⟨B,hB,hbound⟩ := continuedPhysicalRowKernel_cauchy S hS hmax P hPS η u W0 W1 a b ha hW
    X Y Z hY x z l r C N hC hpoly
  apply Continuation.vertical_integral_eq_of_even_envelope
    (continuedPhysicalRowKernel S hS hmax P hPS η u W0 W1 X Y Z x · z) cauchy cauchy_integrable
    (by simp [cauchy]) cauchy_tendsto hlr _ hbound
  intro w hw
  exact continuedPhysicalRowKernel_differentiableAt_w eps heps S hS hfirst hmax P hPS η u hu
    W0 W1 a b ha hW X Y Z hY x w z hx (hl.trans hw.1) hz (by linarith [hw.1]) |>.differentiableWithinAt

variable (W0 W1 : 𝒮ℂ) (a b : ℝ) (ha : 0<a) (hW : Function.support W1⊆Icc a b)
  (X Y Z : ℝ) (hY : 0<Y) (x z : ℂ) (l r : ℝ) (hlr : l≤r) (hl : (1/2:ℝ)≤l) (hx : (7/8:ℝ)≤x.re)
  (hz : (17/50:ℝ)≤z.re) (hxw : 1+eps≤x.re+1/2)
include hx hz hxw

lemma physicalRow_w_height_bound :
    ∃C : ℝ,0<C ∧ ∀v : ℝ,(1/2:ℝ)≤v → ∀t : ℝ,
      ‖star (calibrationForSet S hmax |>.residueMonoid u.val)*
        physicalCompensatedRow S hS (Finset.univ.image P) (contourTupleOutside S P hPS) η u x ((v:ℂ)+t*I) z‖≤
          C*height t^2 := by
  obtain ⟨C,hC,hbound⟩ := calibrated_physicalRow_w_growth (eps/2) S hS hfirst hmax _
    (contourTupleOutside S P hPS) η u hu x z hx hz <| by linarith
  refine ⟨9*C,by positivity,?_⟩
  intro v hv t
  have hb := hbound ((v:ℂ)+t*I) <| by simpa using hv
  simp only [add_im,ofReal_im,mul_im,ofReal_re,I_im,mul_one,I_re,mul_zero,add_zero,zero_add] at hb
  apply hb.trans
  have h3 : (3+|t|)^2≤9*height t^2 := by
    unfold height
    nlinarith [abs_nonneg t]
  nlinarith

include ha hW hY hlr hl in
theorem nonprincipal_w_integral_eq :
    (∫t : ℝ,continuedPhysicalRowKernel S hS hmax P hPS η u W0 W1 X Y Z x ((l:ℂ)+t*I) z)=
      ∫t : ℝ,continuedPhysicalRowKernel S hS hmax P hPS η u W0 W1 X Y Z x ((r:ℂ)+t*I) z := by
  obtain ⟨C,hC,hbound⟩ := physicalRow_w_height_bound eps heps S hS hfirst hmax P hPS η u hu x z hx hz hxw
  exact nonprincipal_w_integral_eq_of_polynomial eps heps S hS hfirst hmax P hPS η u hu
    W0 W1 a b ha hW X Y Z hY x z l r C 2 hC.le hlr (by linarith) (by linarith)
    hz (by linarith) fun v hv t=>hbound v (hl.trans hv.1) t

end
open MeasureTheory

local instance : Countable HeckeO := ActualEisensteinCubic.latticeCoordEquiv.injective.countable
local instance : MeasurableSpace FreeRow := ⊤
local instance : MeasurableSingletonClass FreeRow := ⟨fun _=>trivial⟩

variable {K : ℕ} (eps : ℝ) (heps : 0<eps) (heps' : eps≤5/2) (S : HeckeIdeals)
  (hS : SourceExclusions S) (hfirst : FirstTail (eps/2) S) (hmax : ∀P∈S,P.IsMaximal)
  (P : Fin K→PrimeIdeal) (hP : Function.Injective P) (hPS : ∀i,(P i).val∉S) (η : Character)
  (u : FreeRow) (hu : u.val≠1) (W0 W1 : 𝒮ℂ)

def shiftedRowInner (X Y Z l : ℝ) (q : ℝ×ℝ) : ℂ :=
  ∫t : ℝ,continuedPhysicalRowKernel S hS hmax P hPS η u W0 W1 X Y Z
    ((3:ℂ)+q.1*I) ((l:ℂ)+t*I) ((2:ℂ)+q.2*I)

include heps heps' hfirst hP hu in
theorem rowIntegral_w_shift (a0 b0 a1 b1 : ℝ) (ha0 : 0<a0) (ha1 : 0<a1)
    (hW0 : Function.support W0⊆Icc a0 b0) (hW1 : Function.support W1⊆Icc a1 b1)
    (X Y Z : ℝ) (hX : 0<X) (hY : 0<Y) (hZ : 0<Z) (l : ℝ) (hl : (1/2:ℝ)≤l) (hl3 : l≤3) :
    Integrable (shiftedRowInner S hS hmax P hPS η u W0 W1 X Y Z l) (volume.prod volume) ∧
    rowIntegral η S (calibrationForSet S hmax)
      (fun i=>CompletedGauss.primaryGenerator (P i).val) W0 W1 X Y Z u=
      ((1/(2*Real.pi):ℝ):ℂ)^3*
        ∫q : ℝ×ℝ,shiftedRowInner S hS hmax P hPS η u W0 W1 X Y Z l q ∂(volume.prod volume) := by
  let p := fun i=>CompletedGauss.primaryGenerator (P i).val
  have hp := fun i=>supported_primeGenerator_prime (P i)
    (outside_prime_supported S hS.bad (P i) <| hPS i) |>.ne_zero
  let e : FreeRow→NonzeroFrequency := fun u=>⟨u.val,u.property.1⟩
  have hF := compensatedRows_counting_product_integrable e (fun a b h=>Subtype.ext <| congrArg (fun v : NonzeroFrequency=>v.val) h) η S (calibrationForSet S hmax) p hp
    W0 W1 a0 b0 a1 b1 ha0 ha1 hW0 hW1 X Y Z hX hY hZ
  have hi := Measure.ae_count_iff.mp hF.prod_right_ae u
  have heq (q : ℝ×ℝ) :
      (∫t : ℝ,compensatedRowOnLines η S (calibrationForSet S hmax) p W0 W1 X Y Z (e u) (q,t))=
        shiftedRowInner S hS hmax P hPS η u W0 W1 X Y Z l q := by
    have hs := nonprincipal_w_integral_eq eps heps S hS hfirst hmax P hPS η u hu W0 W1
      a1 b1 ha1 hW1 X Y Z hY ((3:ℂ)+q.1*I) ((2:ℂ)+q.2*I) l 3 hl3 hl
      (by norm_num) (by norm_num) <| by norm_num;linarith
    unfold shiftedRowInner
    rw [hs]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun t=>continuedPhysicalRowKernel_initial S hS hmax P hP hPS
      η u W0 W1 X Y Z (q,t) |>.symm
  refine ⟨?_,?_⟩
  · exact hi.integral_prod_left.congr <| Filter.Eventually.of_forall heq
  · unfold rowIntegral
    rw [integral_prod _ hi]
    congr 1
    exact integral_congr_ae <| Filter.Eventually.of_forall heq

end OAI.SevenEighths.ProbeHighRowFamily
