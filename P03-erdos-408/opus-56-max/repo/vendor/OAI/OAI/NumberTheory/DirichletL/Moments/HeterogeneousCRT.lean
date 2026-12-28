module

public import OAI.NumberTheory.DirichletL.Moments.Local

public section

namespace OAI

open scoped Classical

namespace SevenEighths.CenteredMomentHeterogeneousCRT

open CenteredMomentCorrelation

theorem fullCorrelation_three_equiv {ι X Y R : Type*} [Fintype ι]
    [Fintype X] [Fintype Y] [CommRing R]
    {Xi Yi Ri : ι → Type*} [∀ i, Fintype (Xi i)] [∀ i, Fintype (Yi i)]
    [∀ i, CommRing (Ri i)]
    (eX : X ≃ ∀ i, Xi i) (eY : Y ≃ ∀ i, Yi i) (eR : R ≃+* ∀ i, Ri i)
    (left) (right)
    (li : ∀ i, Xi i → Ri i) (ri : ∀ i, Yi i → Ri i)
    (hl : ∀ x i, eR (left x) i = li i (eX x i))
    (hr : ∀ y i, eR (right y) i = ri i (eY y i))
    (f : ∀ i, Xi i → ℂ) (g : ∀ i, Yi i → ℂ) (k) :
    fullCorrelation left right (fun x => ∏ i, f i (eX x i))
      (fun y => ∏ i, g i (eY y i)) k =
      ∏ i, fullCorrelation (li i) (ri i) (f i) (g i) (eR k i) := by
  rw [← show fullCorrelation (fun (x : ∀ i, Xi i) i => li i (x i)) (fun (y : ∀ i, Yi i) i => ri i (y i)) (fun x => ∏ i, f i (x i)) (fun y => ∏ i, g i (y i)) (eR k) = ∏ i, fullCorrelation (li i) (ri i) (f i) (g i) ((eR k) i) by
      have hterm (x : ∀ i, Xi i) (y : ∀ i, Yi i) :
          (if (fun i => li i (x i)) - (fun i => ri i (y i)) = eR k
           then (∏ i, f i (x i)) * star (∏ i, g i (y i)) else 0) =
          ∏ i, if li i (x i) - ri i (y i) = (eR k) i then f i (x i) * star (g i (y i)) else 0 := by
        by_cases h : ∀ i, li i (x i) - ri i (y i) = (eR k) i
        · simp only [show (fun i => li i (x i)) - (fun i => ri i (y i)) = eR k from funext h, ite_true, h, star_prod, Finset.prod_mul_distrib]
        · obtain ⟨i, hi⟩ := not_forall.mp h
          rw [ite_eq_right (fun h => hi (congrFun h i))]
          symm
          apply Finset.prod_eq_zero (Finset.mem_univ i)
          simp only [hi, ite_false]
      simp only [fullCorrelation]
      simp_rw [hterm]
      calc
        _ = _ := by
          apply Finset.sum_congr rfl
          intro x _
          exact (Fintype.prod_sum (fun i y =>
            if li i _ - ri i y = (eR k) i then f i _ * star (g i y) else 0)).symm
        _ = _ := (Fintype.prod_sum (fun i x => ∑ y : Yi i,
          if li i x - ri i y = (eR k) i then f i x * star (g i y) else 0)).symm]
  unfold fullCorrelation
  apply Fintype.sum_equiv eX
  intro x
  apply Fintype.sum_equiv eY
  intro y
  simp only [show left x - right y = k ↔ (fun i => li i (eX x i)) - (fun i => ri i _) = eR k by
      rw [← eR.injective.eq_iff, map_sub, show eR _ = fun i => li i (eX x i) by grind, show eR _ = fun i => ri i (eY y i) by grind]]
