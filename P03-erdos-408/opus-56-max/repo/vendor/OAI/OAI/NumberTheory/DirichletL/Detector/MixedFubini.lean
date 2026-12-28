module

public import OAI.NumberTheory.DirichletL.Detector.RawPhysicalIntegral

@[expose] public noncomputable section

namespace OAI

open MeasureTheory

namespace SevenEighths.ProbePhysical

variable {A : Type*}

lemma count_product {B } [Countable A] [Countable B]
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSingletonClass A] [MeasurableSingletonClass B] :
    (Measure.count:Measure A).prod (Measure.count:Measure B)=Measure.count := by
  apply Measure.ext_of_singleton
  rintro ⟨a,b⟩
  rw [←Set.singleton_prod_singleton,Measure.prod_prod]
  simp

def quadShuffle {B C D : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace C] [MeasurableSpace D] : (A×B)×(C×D) ≃ᵐ (A×C)×(B×D) where
  toFun p := ((p.1.1,p.2.1),(p.1.2,p.2.2))
  invFun p := ((p.1.1,p.2.1),(p.1.2,p.2.2))
  left_inv p := rfl
  right_inv p := rfl
  measurable_toFun := by change Measurable (fun p : (A×B)×(C×D)=>((p.1.1,p.2.1),(p.1.2,p.2.2)));fun_prop
  measurable_invFun := by change Measurable (fun p : (A×C)×(B×D)=>((p.1.1,p.2.1),(p.1.2,p.2.2)));fun_prop

def physicalNestingEquiv {B C D E F : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace C] [MeasurableSpace D] [MeasurableSpace E] [MeasurableSpace F] :
    (A×(B×C))×((D×E)×F) ≃ᵐ A×(F×(D×(B×(E×C)))) where
  toFun p := (p.1.1,(p.2.2,(p.2.1.1,(p.1.2.1,(p.2.1.2,p.1.2.2)))))
  invFun p := ((p.1,(p.2.2.2.1,p.2.2.2.2.2)),((p.2.2.1,p.2.2.2.2.1),p.2.1))
  left_inv p := rfl
  right_inv p := rfl
  measurable_toFun := by
    change Measurable (fun p : (A×(B×C))×((D×E)×F)=>
      (p.1.1,(p.2.2,(p.2.1.1,(p.1.2.1,(p.2.1.2,p.1.2.2))))))
    fun_prop
  measurable_invFun := by
    change Measurable (fun p : A×(F×(D×(B×(E×C))))=>
      ((p.1,(p.2.2.2.1,p.2.2.2.2.2)),((p.2.2.1,p.2.2.2.2.1),p.2.1)))
    fun_prop

lemma integral_count_eq_tsum [Countable A] [MeasurableSpace A]
    [MeasurableSingletonClass A] (f : A→ℂ) (hf : Integrable f Measure.count) :
    ∫a,f a ∂Measure.count =∑'a,f a := by
  simpa using integral_countable hf

theorem integral_physical_nesting {B C : Type*} [Countable A] [Countable B] [Countable C]
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]
    [MeasurableSingletonClass A] [MeasurableSingletonClass B] [MeasurableSingletonClass C]
    (F : A× ℝ× ℝ× B× ℝ×C →ℂ)
    (hF : Integrable F ((Measure.count:Measure A).prod (volume.prod (volume.prod
      ((Measure.count:Measure B).prod (volume.prod Measure.count)))))) :
    ∫p,F p ∂ (Measure.count:Measure A).prod (volume.prod (volume.prod
      ((Measure.count:Measure B).prod (volume.prod (Measure.count:Measure C))))) =
      ∑'a : A,∫w : ℝ,∫t : ℝ,∑'b : B,∫z : ℝ,∑'c : C,F (a,(w,(t,(b,(z,c))))) := by
  rw [integral_prod _ hF,integral_count_eq_tsum _ hF.integral_prod_left]
  apply tsum_congr
  intro a
  have ha := (Measure.ae_count_iff.mp hF.prod_right_ae) a
  rw [integral_prod _ ha]
  apply integral_congr_ae
  filter_upwards [ha.prod_right_ae] with w hw
  rw [integral_prod _ hw]
  apply integral_congr_ae
  filter_upwards [hw.prod_right_ae] with t ht
  rw [integral_prod _ ht,integral_count_eq_tsum _ ht.integral_prod_left]
  apply tsum_congr
  intro b
  have hb := (Measure.ae_count_iff.mp ht.prod_right_ae) b
  rw [integral_prod _ hb]
  apply integral_congr_ae
  filter_upwards [hb.prod_right_ae] with z hz
  exact integral_count_eq_tsum _ hz
