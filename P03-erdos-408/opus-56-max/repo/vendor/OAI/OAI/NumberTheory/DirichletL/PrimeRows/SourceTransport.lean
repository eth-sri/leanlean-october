module

public import OAI.NumberTheory.DirichletL.PrimeRows.WZTransport
public import OAI.NumberTheory.DirichletL.PrimeRows.XShift

public section

namespace OAI

open MeasureTheory Set Complex

namespace SevenEighths.ProbeHighRowFamily

open HeckeFamily HeckeInverseAmplification ProbePhysical ProbeMellinBoundary

private lemma height_integral_wzx (f : HeightSpace→ℂ) (hf : Integrable f heightMeasure) :
    ∫p : HeightSpace,f p ∂heightMeasure =∫w : ℝ,∫z : ℝ,∫x : ℝ,f ((x,z),w) := by
  rw [integral_prod_symm _ hf]
  apply integral_congr_ae
  filter_upwards [hf.prod_left_ae] with w hw
  exact integral_prod_symm _ hw

theorem rowIntegral_source_lines {K : ℕ}
    (e σ υ r : ℝ) (he : 0<e) (he' : e<1/1000)
    (hσ : (7/8:ℝ)≤σ) (hσβ : HeckeZeroSupremum.beta+8*e≤σ) (hσ3 : σ≤3)
    (hυ : (1/2:ℝ)≤υ) (hυ3 : υ≤3) (hr : (17/50:ℝ)≤r)
    (S : Finset (Ideal O)) (hS : SourceExclusions S) (hmax : ∀P∈S,P.IsMaximal)
    (hfirst : FirstTail (1/4) S) (P : Fin K→PrimeIdeal) (hP : Function.Injective P)
    (hPS : ∀i,(P i).val∉S) (η : Character) (u : FreeRow) (hu : u.val≠1)
    (W0 W1 : SchwartzMap ℝ ℂ) (a0 b0 a1 b1 : ℝ) (ha0 : 0<a0) (ha1 : 0<a1)
    (hW0 : Function.support W0⊆Icc a0 b0) (hW1 : Function.support W1⊆Icc a1 b1)
    (X Y Z : ℝ) (hX : 0<X) (hY : 0<Y) (hZ : 0<Z) :
    Integrable (continuedRowOnLines S hS hmax P hPS η u W0 W1 X Y Z σ υ r) heightMeasure ∧
    rowIntegral η S (calibrationForSet S hmax)
      (fun i=>CompletedGauss.primaryGenerator (P i).val) W0 W1 X Y Z u=
      ((1/(2*Real.pi):ℝ):ℂ)^3*
        ∫p : HeightSpace,continuedRowOnLines S hS hmax P hPS η u W0 W1 X Y Z σ υ r p ∂heightMeasure := by
  obtain ⟨_,hphysical⟩ := show Integrable (continuedRowOnLines S hS hmax P hPS η u W0 W1 X Y Z 3 υ 2) heightMeasure ∧ rowIntegral η S (calibrationForSet S hmax) (fun i=>CompletedGauss.primaryGenerator (P i).val) W0 W1 X Y Z u= ((1/(2*Real.pi):ℝ):ℂ)^3* ∫p : HeightSpace,continuedRowOnLines S hS hmax P hPS η u W0 W1 X Y Z 3 υ 2 p ∂heightMeasure by
      have hβ : HeckeZeroSupremum.beta+8*(1/2000)≤3 := by linarith [HeckeZeroSupremum.beta_le_one]
      have hi (q : ℝ) (hq : 17/50 ≤q) :
          Integrable (continuedRowOnLines S hS hmax P hPS η u W0 W1 X Y Z 3 υ q) heightMeasure :=
        continuedPhysicalRowKernel_integrable (1/2000) 3 υ q (by norm_num) (by norm_num) (by norm_num) hβ hυ hq
          S hS hmax hfirst P hP hPS η u hu W0 W1 a0 b0 a1 b1 ha0 ha1 hW0 hW1 X Y Z hX hY hZ
      obtain ⟨_,hphysical⟩ := rowIntegral_w_shift (1/2) (by norm_num) (by norm_num) S hS (by grind) hmax P hP hPS
        η u hu W0 W1 a0 b0 a1 b1 ha0 ha1 hW0 hW1 X Y Z hX hY hZ υ hυ hυ3
      have hinner : ∫q : ℝ×ℝ,shiftedRowInner S hS hmax P hPS η u W0 W1 X Y Z υ q ∂ volume.prod volume =
          ∫p : HeightSpace,continuedRowOnLines S hS hmax P hPS η u W0 W1 X Y Z 3 υ 2 p ∂heightMeasure :=
        (integral_prod _ (hi 2 (by norm_num))).symm
      have hz := continuedRowOnLines_z_transport _ 3 υ 2 2 (by norm_num) (by norm_num)
        (by norm_num) hβ hυ (by norm_num) le_rfl S hS hmax hfirst P hP hPS η u hu W0 W1 a0 b0 a1 b1 ha0 ha1 hW0 hW1
        X Y Z hX hY hZ
      grind
  have hβ3 := hσβ.trans hσ3
  have hz : ∫p : HeightSpace,continuedRowOnLines S hS hmax P hPS η u W0 W1 X Y Z 3 υ r p ∂heightMeasure =
      ∫p : HeightSpace,continuedRowOnLines S hS hmax P hPS η u W0 W1 X Y Z 3 υ 2 p ∂heightMeasure := by
    by_cases hr2 : r≤2
    · exact continuedRowOnLines_z_transport e 3 υ r 2 he he' (by norm_num) hβ3 hυ hr hr2
        S hS hmax hfirst P hP hPS η u hu W0 W1 a0 b0 a1 b1 ha0 ha1 hW0 hW1 X Y Z hX hY hZ
    · exact (continuedRowOnLines_z_transport e 3 υ 2 r he he' (by norm_num) hβ3 hυ (by norm_num) (le_of_not_ge hr2)
        S hS hmax hfirst P hP hPS η u hu W0 W1 a0 b0 a1 b1 ha0 ha1 hW0 hW1 X Y Z hX hY hZ).symm
  have hx := show ∫p : HeightSpace,continuedRowOnLines S hS hmax P hPS η u W0 W1 X Y Z σ υ r p ∂heightMeasure = ∫p : HeightSpace,continuedRowOnLines S hS hmax P hPS η u W0 W1 X Y Z 3 υ r p ∂heightMeasure by
      have hi (q : ℝ) (hq : σ≤q) :
          Integrable (continuedRowOnLines S hS hmax P hPS η u W0 W1 X Y Z q υ r) heightMeasure :=
        continuedPhysicalRowKernel_integrable e q υ r he he' (hσ.trans hq) (hσβ.trans hq) hυ hr
          S hS hmax hfirst P hP hPS η u hu W0 W1 a0 b0 a1 b1 ha0 ha1 hW0 hW1 X Y Z hX hY hZ
      rw [height_integral_wzx _ (hi σ le_rfl),height_integral_wzx _ (hi 3 hσ3)]
      apply integral_congr_ae
      apply Filter.Eventually.of_forall
      intro tw
      apply integral_congr_ae
      apply Filter.Eventually.of_forall
      intro tz
      exact first_x_integral_eq e (1/4) he he' (by norm_num) S hS
        (hfirst.of_ge_one_fiftieth (by norm_num)) hmax P hPS η u W0 W1 X Y Z hZ
        (υ+tw*I) (r+tz*I) σ 3 hσ3 (by linarith) hσβ
        (by simp;linarith) (by simpa using hr) (by simp;linarith)
  exact ⟨continuedPhysicalRowKernel_integrable e σ υ r he he' hσ hσβ hυ hr
        S hS hmax hfirst P hP hPS η u hu W0 W1 a0 b0 a1 b1 ha0 ha1 hW0 hW1 X Y Z hX hY hZ,hphysical.trans (by grind)⟩
