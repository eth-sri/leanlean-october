module

public import OAI.NumberTheory.DirichletL.Detector.TupleMellin
public import OAI.NumberTheory.DirichletL.Detector.TupleProducts
public import OAI.NumberTheory.DirichletL.Detector.CompensationActual

@[expose] public noncomputable section

namespace OAI.SevenEighths.ProbePhysical
open scoped Classical
open HeckeInverseAmplification

lemma sourceRowSummand_summable (η : HeckeFamily.Character) (S : EisIdeals)
    (C : CalibrationData) (D : EisIdeal) (x w z : ℂ)
    (hx : 3/2<x.re) (hw : 2<w.re) (hz : 1<z.re) :
    Summable fun u : FreeRow=>star (C.residueMonoid u.val)*frequencyWeight z ⟨u.val,u.property.1⟩*
      markedIdealHighSeries S D η u.val x w z := by
  let e : FreeRow×(EisIdeal×EisIdeal)×EisIdeal×EisIdeal→FullHighIndex := fun p=>(⟨p.1.val,p.1.property.1⟩,p.2)
  have he : Function.Injective e := by
    intro a b h
    apply Prod.ext
    · grind
    · exact congrArg (·.2) h
  have hs := fullHighSummand_summable S D η x w z hx hw hz
    (fun H=>star <| C.residueMonoid H.val)
    (fun H=>by simpa using C.residueMonoid_norm_le_one H.val) |>.comp_injective he
  apply hs.prod.congr
  intro u
  dsimp only [Function.comp_def,e]
  exact tsum_mul_left (a:=star (C.residueMonoid u.val)*frequencyWeight z ⟨u.val,u.property.1⟩)
    (f:=fun c : (EisIdeal×EisIdeal)×EisIdeal×EisIdeal=>markedIdealHighSummand S D η u.val x w z c.1.1 c.1.2 c.2.1 c.2.2)

section
variable {K : ℕ} (η : HeckeFamily.Character)

def tupleIndexedCoefficient (p : Fin K→Eis)
    (J : Finset <| Fin K) (x w : ℂ) : ℂ :=
  (-1:ℂ)^J.card*(∏i∈J,(elementNorm <| p i:ℂ)^(-w))*
    (∏i∈Finset.univ\J,star (HeckeFamily.elementCoeff η <| p i)*(elementNorm <| p i:ℂ)^x)

variable (S : EisIdeals)

def indexedCompensatedHigh (p : Fin K→Eis) (u : Eis) (x w z : ℂ) : ℂ :=
  ∑J∈(Finset.univ:Finset (Fin K)).powerset,tupleIndexedCoefficient η p J x w*
    markedIdealHighSeries S ⟮∏i∈Finset.univ\J,p i⟯ η u x w z

variable (C : CalibrationData) (p : Fin K→Eis) (hp : ∀i,p i≠0) (x w z : ℂ)
include hp

lemma tupleSourceSeries_common_scale :
    tupleSourceSeries η S C p x w z=
      (∏i,(elementNorm <| p i:ℂ)^(z-1))*
        ∑J∈(Finset.univ:Finset (Fin K)).powerset,tupleIndexedCoefficient η p J x w*
          sourceRowSeries η S C ⟮∏i∈Finset.univ\J,p i⟯ x w z := by
  unfold tupleSourceSeries
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro J hJ
  have he := tuple_source_scalar η p hp J x w z
  unfold tupleIndexedCoefficient
  grind

theorem tupleSourceSeries_eq_rows (hx : 3/2<x.re) (hw : 2<w.re) (hz : 1<z.re) :
    tupleSourceSeries η S C p x w z=
      (∏i,(elementNorm <| p i:ℂ)^(z-1))*
        ∑'u : FreeRow,star (C.residueMonoid u.val)*frequencyWeight z ⟨u.val,u.property.1⟩*
          indexedCompensatedHigh η S p u.val x w z := by
  rw [tupleSourceSeries_common_scale η S C p hp]
  congr 1
  let f : Finset (Fin K)→FreeRow→ℂ := fun J u=>tupleIndexedCoefficient η p J x w*
    (star (C.residueMonoid u.val)*frequencyWeight z ⟨u.val,u.property.1⟩*
      markedIdealHighSeries S ⟮∏i∈Finset.univ\J,p i⟯ η u.val x w z)
  have hf (J : Finset <| Fin K) : Summable <| f J :=
    sourceRowSummand_summable η S C _ x w z hx hw hz |>.mul_left _
  have hsum := Summable.tsum_finsetSum (s:=(Finset.univ:Finset (Fin K)).powerset)
    (f:=f) fun J _=>hf J
  unfold sourceRowSeries
  simp only [←tsum_mul_left]
  change (∑J∈(Finset.univ:Finset (Fin K)).powerset,∑'u,f J u)=_
  rw [←hsum]
  apply tsum_congr
  intro u
  unfold indexedCompensatedHigh
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro J hJ
  ring

end
open CompletedGauss CanonicalQuadraticSieve

lemma span_tupleProduct {K : ℕ} (p : Fin K→Eis) (J : Finset <| Fin K) :
    ⟮∏i∈J,p i⟯=∏i∈J,⟮p i⟯ := by
  induction J using Finset.induction_on with
  | empty => simp
  | @insert i J hi ih =>
    rw [Finset.prod_insert hi,←Ideal.span_singleton_mul_span_singleton,ih,Finset.prod_insert hi]

lemma primaryTuple_norm (P : PrimeIdeal) (hP : Supported P.val) :
    elementNorm (primaryGenerator P.val)=𝒩 P.val := by
  unfold elementNorm
  rw [span_primaryGenerator_of_supported P.val hP]

theorem indexedCompensatedHigh_principal {K : ℕ} (η : HeckeFamily.Character) (S : EisIdeals)
    (P : Fin K→PrimeIdeal) (hP : Function.Injective P) (hs : ∀i,Supported (P i).val)
    (x w z : ℂ) :
    indexedCompensatedHigh η S (fun i=>primaryGenerator (P i).val) 1 x w z=
      spectralCompensatedHigh S (Finset.univ.image P) η x w z
        (fun Q=>star (HeckeFamily.idealCoeff η Q.val)*(Ideal.absNorm Q.val:ℂ)^x)
        (fun Q=>(Ideal.absNorm Q.val:ℂ)^(-w)) := by
  unfold indexedCompensatedHigh spectralCompensatedHigh
  rw [Finset.powerset_image,Finset.sum_image (Finset.image_injective hP).injOn]
  apply Finset.sum_congr rfl
  intro J hJ
  rw [Finset.card_image_of_injective J hP,←Finset.image_sdiff _ _ hP]
  simp only [Finset.prod_image hP.injOn]
  have hnorm (i : Fin K) : (elementNorm <| primaryGenerator (P i).val:ℂ)=(Ideal.absNorm (P i).val:ℂ) := by
    rw [primaryTuple_norm (P i) <| hs i]
    norm_cast
  have hc (i : Fin K) : HeckeFamily.elementCoeff η (primaryGenerator (P i).val)=
      HeckeFamily.idealCoeff η (P i).val := targetMonoid_primaryGenerator η (P i).val <| hs i
  simp only [tupleIndexedCoefficient,hnorm,hc,span_tupleProduct,
    span_primaryGenerator_of_supported _ <| hs _]

end OAI.SevenEighths.ProbePhysical
