module

public import OAI.NumberTheory.DirichletL.PrimeRows.NonprincipalContour

@[expose] public noncomputable section

namespace OAI.SevenEighths.ProbeHighRowFamily

section
open scoped Classical
open Set Complex HeckeFamily HeckeInverseAmplification ProbePhysical

lemma reciprocal_differentiableAt_of_nonzero (χ : Character) (s : ℂ) (h0 : s≠0)
    (hnz : ¬(χ.residue=1 ∧ s=1) → LFunction χ s≠0) :
    DifferentiableAt ℂ (HeckeReciprocal.reciprocal χ) s := by
  by_cases hχ : χ.residue=1
  · have hr : HeckeReciprocal.regularizedL χ s≠0 := by
      by_cases hs : s=1
      · subst s
        exact HeckeReciprocal.regularizedL_ne_zero_at_one χ hχ
      · rw [HeckeReciprocal.regularizedL_eq χ h0 hs]
        grind
    rw [show HeckeReciprocal.reciprocal χ=(fun z=>(z-1)/HeckeReciprocal.regularizedL χ z) by
      funext z
      simp only [HeckeReciprocal.reciprocal,ite_eq_left hχ]]
    exact differentiableAt_id.sub_const 1 |>.div
      (HeckeReciprocal.regularizedL_differentiableAt χ h0) hr
  · rw [show HeckeReciprocal.reciprocal χ=(fun z=>(LFunction χ z)⁻¹) by
        funext z
        simp only [HeckeReciprocal.reciprocal,ite_eq_right hχ]]
    exact LFunction_differentiableAt χ h0 (Or.inr hχ) |>.inv <| hnz <| by simp [hχ]

theorem physicalCompensatedRow_buffered_differentiableAt_x
    (eps : ℝ) (heps : 0<eps) (S : HeckeIdeals) (hS : SourceExclusions S)
    (hfirst : FirstTail (eps/2) S) (T : Finset PrimeIdeal) (hT : ∀P∈T,P.val∉S)
    (η : Character) (u : FreeRow) (x w z : ℂ)
    (hx : (51/100:ℝ)≤x.re) (hw : -(1/100:ℝ)≤w.re) (hz : (17/50:ℝ)≤z.re)
    (hxw : 1+eps≤x.re+w.re)
    (hnz : ¬((targetRow η u |>.excludePrimes S hS.prime).residue=1 ∧ x=1) →
      LFunction (targetRow η u |>.excludePrimes S hS.prime) x≠0) :
    DifferentiableAt ℂ (physicalCompensatedRow S hS T hT η u · w z) x := by
  have hx0 : x≠0 := by intro h;norm_num [h] at hx
  unfold physicalCompensatedRow continuedCompensatedRow
  apply DifferentiableAt.mul
  · exact reciprocal_differentiableAt_of_nonzero _ x hx0 hnz |>.const_mul _
  · apply DifferentiableAt.mul
    · exact continuedCorrection_first_boundary_x eps heps (markExclusions S T)
        (markedSourceExclusions S hS T) (marked_firstTail (eps/2) S hfirst T) η u x w z
        hx hw hz hxw |>.differentiableAt
    · apply DifferentiableAt.fun_finsetProd
      intro P hP
      exact continuedCompensatedLocal_first_differentiableAt_x η u P.val _
        (by exact_mod_cast hS.tail.norm_four P.val <| hT P.val P.property) x w z (by linarith) <| by linarith

lemma sourceMellinWeight_differentiable_x (W0 W1 : 𝒮ℂ)
    (X Y Z : ℝ) (hZ : 0<Z) (w z : ℂ) :
    Differentiable ℂ (sourceMellinWeight W0 W1 X Y Z · w z) := by
  unfold sourceMellinWeight
  fun_prop (disch := exact Or.inl <| Complex.ofReal_ne_zero.mpr hZ.ne')

variable {K : ℕ} (eps : ℝ) (heps : 0<eps) (S : HeckeIdeals) (hS : SourceExclusions S)
  (hfirst : FirstTail (eps/2) S) (hmax : ∀P∈S,P.IsMaximal) (P : Fin K→PrimeIdeal)
  (hPS : ∀i,(P i).val∉S) (η : Character) (u : FreeRow) (W0 W1 : 𝒮ℂ) (X Y Z : ℝ)
  (hZ : 0<Z)
include heps hfirst hZ

theorem continuedPhysicalRowKernel_buffered_differentiableAt_x (x w z : ℂ)
    (hx : (51/100:ℝ)≤x.re) (hw : -(1/100:ℝ)≤w.re) (hz : (17/50:ℝ)≤z.re)
    (hxw : 1+eps≤x.re+w.re)
    (hnz : ¬((targetRow η u |>.excludePrimes S hS.prime).residue=1 ∧ x=1) →
      LFunction (targetRow η u |>.excludePrimes S hS.prime) x≠0) :
    DifferentiableAt ℂ (continuedPhysicalRowKernel S hS hmax P hPS η u W0 W1 X Y Z · w z) x :=
  ((sourceMellinWeight_differentiable_x W0 W1 X Y Z hZ w z x).mul_const _ |>.mul_const _).mul
    <| physicalCompensatedRow_buffered_differentiableAt_x eps heps S hS hfirst _
      (contourTupleOutside S P hPS) η u x w z hx hw hz hxw hnz |>.const_mul _

theorem buffered_x_rectangle (w z : ℂ) (l r T : ℝ)
    (hl : (51/100:ℝ)≤l) (hr : (51/100:ℝ)≤r) (hw : -(1/100:ℝ)≤w.re)
    (hz : (17/50:ℝ)≤z.re) (hlw : 1+eps≤l+w.re) (hrw : 1+eps≤r+w.re)
    (hnz : ∀x∈(uIcc l r ×ℂ uIcc (-T) T),
      ¬((targetRow η u |>.excludePrimes S hS.prime).residue=1 ∧ x=1) →
        LFunction (targetRow η u |>.excludePrimes S hS.prime) x≠0) :
    let F := fun x=>continuedPhysicalRowKernel S hS hmax P hPS η u W0 W1 X Y Z x w z
    (∫t : ℝ in -T..T,F ((r:ℂ)+t*I))=
      (∫t : ℝ in -T..T,F ((l:ℂ)+t*I))+
        I*((∫v : ℝ in l..r,F ((v:ℂ)+(-T)*I))-(∫v : ℝ in l..r,F ((v:ℂ)+T*I))) := by
  dsimp only
  let F := fun x=>continuedPhysicalRowKernel S hS hmax P hPS η u W0 W1 X Y Z x w z
  have hh : DifferentiableOn ℂ F (uIcc l r ×ℂ uIcc (-T) T) := by
    intro x hx
    have hxlo : min l r≤x.re := hx.1.1
    have hxw : 1+eps≤x.re+w.re := by
      have := le_min (by linarith : 1+eps-w.re≤l) (by linarith : 1+eps-w.re≤r) |>.trans hxlo
      linarith
    exact continuedPhysicalRowKernel_buffered_differentiableAt_x eps heps S hS hfirst hmax P hPS η u
      W0 W1 X Y Z hZ x w z (le_min hl hr |>.trans hxlo) hw hz hxw (hnz x hx) |>.differentiableWithinAt
  have hb := Complex.integral_boundary_rect_eq_zero_of_differentiableOn F
    ((l:ℂ)+(-T)*I) ((r:ℂ)+T*I) <| by simpa using hh
  have hd := congrArg (-I*·) <| by
    simpa [smul_eq_mul] using hb
  ring_nf at hd ⊢
  simp only [I_sq] at hd
  linear_combination hd

end

section
open scoped Classical Topology
open Set Filter HeckeFamily

section
variable (χ : Character)

def detectorEntire (s : ℂ) : ℂ :=
  if χ.residue=1 then HeckeOrigin.poleRemoved χ s else HeckeOrigin.continued χ s

lemma detectorEntire_eq_nonprincipal (hχ : χ.residue≠1) :
    detectorEntire χ=LFunction χ := by
  funext s
  simp only [detectorEntire,HeckeOrigin.continued,ite_eq_right hχ]

lemma detectorEntire_entire : Differentiable ℂ <| detectorEntire χ := by
  by_cases hχ : χ.residue=1
  · rw [show detectorEntire χ=HeckeOrigin.poleRemoved χ by funext s;simp [detectorEntire,hχ]]
    exact HeckeOrigin.poleRemoved_entire χ
  · rw [detectorEntire_eq_nonprincipal χ hχ]
    exact LFunction_entire_nonprincipal χ hχ

lemma detectorEntire_zero_iff {s : ℂ} (hs : 0<s.re) :
    detectorEntire χ s=0 ↔ LFunction χ s=0 ∧ ¬(χ.residue=1 ∧ s=1) := by
  have h0 : s≠0 := by intro h;simp [h] at hs
  by_cases hχ : χ.residue=1
  · simp only [detectorEntire,ite_eq_left hχ]
    by_cases h1 : s=1
    · subst s
      simp [HeckeOrigin.poleRemoved_one_ne_zero χ hχ,hχ]
    · rw [HeckeOrigin.poleRemoved_eq χ h0 h1]
      simp [mul_eq_zero,sub_ne_zero.mpr h1,h1]
  · rw [detectorEntire_eq_nonprincipal χ hχ]
    simp [hχ]

lemma detectorEntire_ne_zero_of_one_lt_re {s : ℂ} (hs : 1<s.re) :
    detectorEntire χ s≠0 := fun hz => LFunction_ne_zero_of_one_lt_re χ hs (detectorEntire_zero_iff χ (by linarith) |>.mp hz).1

variable (T : ℝ)

def detectorZeros : Set ℂ :=
  {s | s∈HeckeDetectorZeros.rectangle T ∧ LFunction χ s=0 ∧ ¬(χ.residue=1 ∧ s=1)}

lemma detectorZeros_finite : detectorZeros χ T |>.Finite := by
  have hc := Complex.analyticOnNhd_univ_iff_differentiable.mpr (detectorEntire_entire χ) |>.preimage_zero_mem_codiscreteWithin
    (detectorEntire_ne_zero_of_one_lt_re χ (by norm_num : 1<(2:ℂ).re))
    (Set.mem_univ (2:ℂ)) isConnected_univ
  convert (HeckeDetectorZeros.rectangle_compact T |>.finite_sdiff_of_mem_codiscreteWithin
    <| codiscreteWithin_mono (Set.subset_univ <| HeckeDetectorZeros.rectangle T) hc) using 1
  ext s
  by_cases hs : s∈HeckeDetectorZeros.rectangle T
  · have hr : 0<s.re := by have h:=hs.1;linarith
    simp [detectorZeros,hs,detectorEntire_zero_iff χ hr]
  · simp [detectorZeros,hs]

def detectorZeroFinset : Finset ℂ := detectorZeros_finite χ T |>.toFinset

@[simp] lemma mem_detectorZeroFinset (s : ℂ) :
    s∈detectorZeroFinset χ T ↔ (51/100:ℝ)≤s.re ∧ s.re≤1 ∧ |s.im|≤T ∧
      LFunction χ s=0 ∧ ¬(χ.residue=1 ∧ s=1) := by
  simp only [detectorZeroFinset,Set.Finite.mem_toFinset,detectorZeros,HeckeDetectorZeros.rectangle,Set.mem_ofPred_eq]
  tauto

end
variable {ι : Type*} [Fintype ι]

variable (χ : ι→Character) (T : ℝ)

def detectorFamilyZeros : Finset (ι × ℂ) :=
  Finset.univ.biUnion fun i=>detectorZeroFinset (χ i) T |>.image fun s=>(i,s)

@[simp] lemma mem_detectorFamilyZeros (i : ι) (s : ℂ) :
    (i,s)∈detectorFamilyZeros χ T ↔ (51/100:ℝ)≤s.re ∧ s.re≤1 ∧ |s.im|≤T ∧
      LFunction (χ i) s=0 ∧ ¬((χ i).residue=1 ∧ s=1) := by
  simp [detectorFamilyZeros]

def detectorRealParts : Finset ℝ :=
  insert (51/100) <| detectorFamilyZeros χ T |>.image fun p=>p.2.re

lemma detectorRealParts_nonempty : detectorRealParts χ T |>.Nonempty :=
  Finset.insert_nonempty _ _

def detectorMaximum : ℝ :=
  detectorRealParts χ T |>.max' <| detectorRealParts_nonempty χ T

lemma detectorMaximum_mem : detectorMaximum χ T∈detectorRealParts χ T :=
  Finset.max'_mem _ _

lemma detectorMaximum_bounds :
    (51/100:ℝ)≤detectorMaximum χ T ∧ detectorMaximum χ T≤1 := by
  constructor
  · exact Finset.le_max' _ _ <| Finset.mem_insert_self _ _
  · apply Finset.max'_le
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl|hx
    · norm_num
    · obtain ⟨⟨i,s⟩,hs,rfl⟩ := Finset.mem_image.mp hx
      exact (mem_detectorFamilyZeros χ T i s |>.mp hs).2.1

lemma detector_zero_re_le_maximum (i : ι) {s : ℂ}
    (hs : (51/100:ℝ)≤s.re) (ht : |s.im|≤T) (hz : LFunction (χ i) s=0)
    (hpole : ¬((χ i).residue=1 ∧ s=1)) : s.re≤detectorMaximum χ T := by
  have hle : s.re≤1 := by
    by_contra hn
    exact LFunction_ne_zero_of_one_lt_re (χ i) (lt_of_not_ge hn) hz
  apply Finset.le_max'
  exact Finset.mem_insert_of_mem <| Finset.mem_image.mpr
    ⟨(i,s),mem_detectorFamilyZeros χ T i s |>.mpr ⟨hs,hle,ht,hz,hpole⟩,rfl⟩

lemma detectorMaximum_attained (hmax : (51/100:ℝ)<detectorMaximum χ T) :
    ∃i s,LFunction (χ i) s=0 ∧ ¬((χ i).residue=1 ∧ s=1) ∧
      |s.im|≤T ∧ s.re=detectorMaximum χ T := by
  have hm := detectorMaximum_mem χ T
  rcases Finset.mem_insert.mp hm with hm|hm
  · exact False.elim <| ne_of_gt hmax hm
  · obtain ⟨⟨i,s⟩,hs,heq⟩ := Finset.mem_image.mp hm
    have hz := mem_detectorFamilyZeros χ T i s |>.mp hs
    grind

lemma detector_nonzero_above_maximum (i : ι) {s : ℂ}
    (hs : detectorMaximum χ T<s.re) (ht : |s.im|≤T)
    (hpole : ¬((χ i).residue=1 ∧ s=1)) : LFunction (χ i) s≠0 := fun hz => (not_lt_of_ge <| detector_zero_re_le_maximum χ T i
    ((detectorMaximum_bounds χ T).1.trans hs.le) ht hz hpole) hs

end
open scoped Classical Topology
open HeckeFamily
variable {ι : Type*} [Fintype ι]

variable (χ : ι→Character)

section
variable (T a e : ℝ) (i : ℕ) (hT : 2<T) (ha : (51/100:ℝ)≤a) (he : 0<e)
  (hmax : detectorMaximum χ (3*(i+1:ℕ)*T)<a+2*e) (j : ι) (t : ℝ) (ht : |t|≤(3*i+2:ℕ)*T) {s : ℂ}
  (hs : s∈Metric.closedBall ((2:ℂ)+t*Complex.I) (2-a-2*e))
include hT ha he hmax ht hs

lemma detector_nonzero_on_buffered_disk
    (hpole : ¬((χ j).residue=1 ∧ s=1)) : LFunction (χ j) s≠0 := by
  have hn : ‖s-((2:ℂ)+t*Complex.I)‖≤2-a-2*e := by simpa only [Metric.mem_closedBall,dist_eq_norm] using hs
  have hr := Complex.abs_re_le_norm <| s-((2:ℂ)+t*Complex.I)
  have hi := Complex.abs_im_le_norm <| s-((2:ℂ)+t*Complex.I)
  norm_num at hr hi
  have hre : a+2*e≤s.re := by linarith [(abs_le.mp <| hr.trans hn).1]
  exact detector_nonzero_above_maximum χ _ j (hmax.trans_le hre) (by
    have ht' := abs_add_le (s.im-t) t
    rw [sub_add_cancel] at ht'
    push_cast at ht ⊢
    nlinarith [hi.trans hn]) hpole

lemma detectorEntire_nonzero_on_buffered_disk :
    detectorEntire (χ j) s≠0 := by
  have hn : ‖s-((2:ℂ)+t*Complex.I)‖≤2-a-2*e := by simpa only [Metric.mem_closedBall,dist_eq_norm] using hs
  have hr := Complex.abs_re_le_norm <| s-((2:ℂ)+t*Complex.I)
  norm_num at hr
  have hre : 0<s.re := by linarith [(abs_le.mp <| hr.trans hn).1]
  intro hz
  obtain ⟨hL,hpole⟩ := detectorEntire_zero_iff (χ j) hre |>.mp hz
  exact detector_nonzero_on_buffered_disk χ T a e i hT ha he hmax j t ht hs hpole hL

end

lemma exists_detector_buffered_bin
    (T e : ℝ) (hT : 2<T) (he : 0<e) (n : ℕ) (hn : 0<n)
    (hwidth : (49/100:ℝ)≤n*e) :
    ∃ i k : ℕ, 1 ≤ i ∧ i ≤ n ∧
      let a : ℝ := 51/100+e*k
      a≤1 ∧ a≤detectorMaximum χ (3*i*T) ∧
      detectorMaximum χ (3*i*T)<a+e ∧
      detectorMaximum χ (3*(i+1:ℕ)*T)<a+2*e ∧
      (51/100<a → ∃j s,LFunction (χ j) s=0 ∧ ¬((χ j).residue=1 ∧ s=1) ∧
        a≤s.re ∧ s.re<a+e ∧ |s.im|≤3*i*T) ∧
      (∀j t,|t|≤(3*i+2:ℕ)*T → ∀s∈Metric.closedBall ((2:ℂ)+t*Complex.I) <| 2-a-2*e,
        detectorEntire (χ j) s≠0) := by
  let M := fun j=>detectorMaximum χ <| 3*(j+1:ℕ)*T
  obtain ⟨i,hk,k,hone,hlo,hhi,hnext⟩ := Detector.exists_buffered_bin M hn he
    (fun j _=>detectorMaximum_bounds χ _) hwidth
  refine ⟨i+1,k,by omega,by omega,hone,hlo,hhi,?_,?_,?_⟩
  · exact hnext
  · intro ha
    obtain ⟨j,s,hz,hpole,ht,hs⟩ := detectorMaximum_attained χ (3*(i+1:ℕ)*T) <| lt_of_lt_of_le ha hlo
    grind
  · intro j t ht s hs
    apply detectorEntire_nonzero_on_buffered_disk χ T (51/100+e*k) e (i+1) hT
      (by nlinarith [Nat.cast_nonneg (α:=ℝ) k]) he hnext j t ht hs

lemma detectorMaximum_eq_nonprincipal (hχ : ∀i,(χ i).residue≠1) (T : ℝ) :
    detectorMaximum χ T=HeckeDetectorZeros.zeroMaximum χ hχ T := by
  have hz (i : ι) : detectorZeroFinset (χ i) T=HeckeDetectorZeros.zeroFinset (χ i) (hχ i) T := by
    ext s
    simp [hχ i]
  have hr : detectorRealParts χ T=HeckeDetectorZeros.realParts χ hχ T := by
    simp only [detectorRealParts,HeckeDetectorZeros.realParts,detectorFamilyZeros,HeckeDetectorZeros.familyZeros,hz]
  unfold detectorMaximum HeckeDetectorZeros.zeroMaximum
  simp only [hr]

end OAI.SevenEighths.ProbeHighRowFamily
