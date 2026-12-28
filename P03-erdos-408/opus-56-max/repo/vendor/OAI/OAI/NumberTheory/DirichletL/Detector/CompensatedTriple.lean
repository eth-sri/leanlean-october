module

public import OAI.NumberTheory.DirichletL.Detector.TuplePrincipal

@[expose] public noncomputable section

namespace OAI

open MeasureTheory

namespace SevenEighths.ProbePhysical

open ProbeMellinBoundary CanonicalQuadraticSieve HeckeInverseAmplification

local notation "O" => ActualEisensteinCubic.O

local notation "Id" => Ideal O

variable {K : ℕ} (η : HeckeFamily.Character) (S : Finset Id)

section
variable (C : CalibrationData)

def compensatedRowSeries (p : Fin K→O) (x w z)  :=
  (∏i,(elementNorm (p i):ℂ)^(z-1))*
    ∑'u : FreeRow,star (C.residueMonoid u.val)*frequencyWeight z ⟨u.val,u.property.1⟩*
      indexedCompensatedHigh η S p u.val x w z

section
variable (W0 W1 : SchwartzMap ℝ ℂ) (p : Fin K→O)

def compensatedRowTripleIntegral (X Y Z)  :=
  (1/(2*Real.pi):ℝ) ^3*∫t : HeightSpace,
    sourceMellinWeight W0 W1 X Y Z (3 +t.1.1*Complex.I)
      (3 +t.2*Complex.I) (2 +t.1.2*Complex.I)*
    compensatedRowSeries η S C p (3 +t.1.1*Complex.I)
      (3 +t.2*Complex.I) (2 +t.1.2*Complex.I) ∂heightMeasure

lemma tupleSourceTripleIntegral_eq_rows
    (hp : ∀i,p i≠0) (X Y Z) :
    tupleSourceTripleIntegral η S C W0 W1 p X Y Z=
      compensatedRowTripleIntegral η S C W0 W1 p X Y Z := by
  unfold tupleSourceTripleIntegral compensatedRowTripleIntegral
  congr 1
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro t
  dsimp only
  congr 1
  rw [tupleSourceSeries_common_scale η S C p hp]
  congr 1
  let f : Finset (Fin K)→FreeRow→ℂ := fun J u=>tupleIndexedCoefficient η p J (3+t.1.1*Complex.I) (3+t.2*Complex.I)*
    (star (C.residueMonoid u.val)*frequencyWeight (2+t.1.2*Complex.I) ⟨u.val,u.property.1⟩*
      markedIdealHighSeries S (Ideal.span {∏i∈Finset.univ\J,p i}) η u.val (3+t.1.1*Complex.I) (3+t.2*Complex.I) (2+t.1.2*Complex.I))
  have hf (J : Finset (Fin K)) : Summable (f J) :=
    (show Summable (fun u : FreeRow=>star (C.residueMonoid u.val)*frequencyWeight (2+t.1.2*Complex.I) ⟨u.val,u.property.1⟩* markedIdealHighSeries S (Ideal.span {∏ i ∈ Finset.univ \ J, p i}) η u.val (3+t.1.1*Complex.I) (3+t.2*Complex.I) (2+t.1.2*Complex.I)) by
        let e : FreeRow× (Id×Id)× Id×Id →FullHighIndex := fun p=>(⟨p.1.val,p.1.property.1⟩,p.2)
        have ht := ((fullHighSummand_summable S (Ideal.span {∏ i ∈ Finset.univ \ J, p i}) η (3+t.1.1*Complex.I) (3+t.2*Complex.I) (2+t.1.2*Complex.I) (by simp) (by norm_num [Complex.add_re,Complex.mul_re]) (by simp)
              (fun H=>star (C.residueMonoid H.val))
              (fun H=>by simpa only [norm_star] using C.residueMonoid_norm_le_one H.val)).comp_injective (show Function.Injective e by
                  intro a b h
                  grind)).prod
        apply ht.congr
        intro u
        exact tsum_mul_left (a:=star (C.residueMonoid u.val)*frequencyWeight (2+t.1.2*Complex.I) ⟨u.val,u.property.1⟩)
          (f:=fun c : (Id×Id)× Id×Id =>markedIdealHighSummand S (Ideal.span {∏ i ∈ Finset.univ \ J, p i}) η u.val (3+t.1.1*Complex.I) (3+t.2*Complex.I) (2+t.1.2*Complex.I) c.1.1 c.1.2 c.2.1 c.2.2)).mul_left _
  unfold sourceRowSeries
  simp only [←tsum_mul_left]
  change ∑J∈Finset.univ.powerset,∑'u,f J u =_
  rw [←Summable.tsum_finsetSum (s:=Finset.univ.powerset)
        (f:=f) (fun J _=>hf J)]
  apply tsum_congr
  intro u
  unfold indexedCompensatedHigh
  rw [Finset.mul_sum]
  grind

end

end

theorem compensatedTuple_eq_row_triple (hS : ∀P∈S,P.IsMaximal) (hpS : ∀P∈S,Prime P)
    (hbad : fixedBadPrimes⊆S) (hSne : S.Nonempty) (W0 W1 : SchwartzMap ℝ ℂ)
    (a0 b0 a1 b1) (ha0 : 0<a0) (ha1 : 0<a1)
    (hW0 : Function.support W0⊆Set.Icc a0 b0) (hW1 : Function.support W1⊆Set.Icc a1 b1)
    (p : Fin K→O) (hp : ∀i,p i≠0)
    (X Y Z : ℝ) (hX : 0<X) (hY : 0<Y) (hZ : 0<Z) :
    compensatedTuple η (calibrationForSet S hS) W0 W1 p X Y Z=
      compensatedRowTripleIntegral η S (calibrationForSet S hS) W0 W1 p X Y Z := by
  rw [show compensatedTuple η (calibrationForSet S hS) W0 W1 p X Y Z= tupleSourceTripleIntegral η S (calibrationForSet S hS) W0 W1 p X Y Z by
      let A : Finset (Fin K)→ℂ := fun J=>(-1)^J.card*
        (elementNorm (∏i∈J,p i)^(-(3/2:ℝ)):ℝ)*
          star (HeckeFamily.elementCoeff η (∏i∈Finset.univ\J,p i))
      let F : Finset (Fin K)→HeightSpace→ℂ := fun J t=>
        sourceMellinWeight W0 W1 (X/elementNorm (∏i∈J,p i)) (Y/elementNorm (∏i∈J,p i))
          (Z*elementNorm (∏i∈Finset.univ\J,p i))
          (3+t.1.1*Complex.I) (3+t.2*Complex.I) (2+t.1.2*Complex.I)*
        sourceRowSeries η S (calibrationForSet S hS) (Ideal.span {∏i∈Finset.univ\J,p i})
          (3+t.1.1*Complex.I) (3+t.2*Complex.I) (2+t.1.2*Complex.I)
      have hF (J : Finset (Fin K)) : Integrable (F J) heightMeasure :=
        sourceRows_initial_integrable η S hS hpS hbad _ W0 W1 a0 b0 a1 b1 ha0 ha1 hW0 hW1
          _ _ _ (div_pos hX (tuple_norm_pos p hp J)) (div_pos hY (tuple_norm_pos p hp J))
          (mul_pos hZ (tuple_norm_pos p hp (Finset.univ\J)))
      have hpoint (J : Finset (Fin K)) (t : HeightSpace) :
          A J*F J t=sourceMellinWeight W0 W1 X Y Z (3+t.1.1*Complex.I)
            (3+t.2*Complex.I) (2+t.1.2*Complex.I)*
          ((-1)^J.card* elementNorm (∏i∈J,p i) ^(2+t.1.2*Complex.I -(3+t.2*Complex.I)-1)*
            star (HeckeFamily.elementCoeff η (∏i∈Finset.univ\J,p i))*
            elementNorm (∏i∈Finset.univ\J,p i) ^(3+t.1.1*Complex.I +(2+t.1.2*Complex.I)-1)*
            sourceRowSeries η S (calibrationForSet S hS) (Ideal.span {∏i∈Finset.univ\J,p i})
              (3+t.1.1*Complex.I) (3+t.2*Complex.I) (2+t.1.2*Complex.I)) := by
        have he := sourceMellinWeight_subset W0 W1 X Y Z (elementNorm (∏i∈J,p i))
          (elementNorm (∏i∈Finset.univ\J,p i)) hX hY hZ (tuple_norm_pos p hp J)
          (tuple_norm_pos p hp (Finset.univ\J))
          (star (HeckeFamily.elementCoeff η (∏i∈Finset.univ\J,p i)))
          (3+t.1.1*Complex.I) (3+t.2*Complex.I) (2+t.1.2*Complex.I)
        grind
      rw [show compensatedTuple η (calibrationForSet S hS) W0 W1 p X Y Z= (1/(2*Real.pi):ℝ)^3 * ∑J∈Finset.univ.powerset,∫t,A J*F J t ∂heightMeasure by
          unfold compensatedTuple ProbeCompensation.tupleOperation
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro J hJ
          dsimp only
          rw [markedPhysicalProbe_eq_source_triple η S hS hpS hbad hSne _ W0 W1 a0 b0 a1 b1 ha0 ha1 hW0 hW1
            _ _ _ (div_pos hX (tuple_norm_pos p hp J)) (div_pos hY (tuple_norm_pos p hp J))
            (mul_pos hZ (tuple_norm_pos p hp (Finset.univ\J)))]
          rw [integral_const_mul]
          change A J*((1/(2*Real.pi):ℝ)^3*∫t,F J t ∂heightMeasure)=_
          ring,←integral_finsetSum _ (fun J _=>(hF J).const_mul (A J))]
      unfold tupleSourceTripleIntegral
      congr 1
      apply integral_congr_ae
      apply Filter.Eventually.of_forall
      intro t
      dsimp only
      unfold tupleSourceSeries
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun J _=>hpoint J t),tupleSourceTripleIntegral_eq_rows η S _ W0 W1 p hp]
