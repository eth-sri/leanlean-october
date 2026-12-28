module

public import OAI.NumberTheory.DirichletL.PrimeRows.BufferedContour
public import OAI.NumberTheory.DirichletL.Hecke.DetectorZeros

@[expose] public noncomputable section

namespace OAI

open Set Filter

open scoped Classical

namespace SevenEighths.ProbeHighRowFamily

open HeckeFamily

section
variable (χ : Character)

def detectorEntire (s)  :=
  if χ.residue=1 then HeckeOrigin.poleRemoved χ s else HeckeOrigin.continued χ s

lemma detectorEntire_eq_nonprincipal (hχ : χ.residue≠1) :
    detectorEntire χ=LFunction χ := by
  funext s
  simp only [detectorEntire,HeckeOrigin.continued,ite_eq_right hχ]

section
variable {s : ℂ}

lemma detectorEntire_zero_iff (hs : 0<s.re) :
    detectorEntire χ s=0 ↔ LFunction χ s=0 ∧ ¬(χ.residue=1 ∧ s=1) := by
  by_cases hχ : χ.residue=1
  · simp only [detectorEntire,ite_eq_left hχ]
    by_cases h1 : s=1
    · subst s
      simp [HeckeOrigin.poleRemoved_one_ne_zero χ hχ,hχ]
    · rw [HeckeOrigin.poleRemoved_eq χ (by
        intro h
        simp [h] at hs) h1]
      grind
  · rw [detectorEntire_eq_nonprincipal χ hχ]
    grind

lemma detectorEntire_ne_zero_of_one_lt_re (hs : 1<s.re) :
    detectorEntire χ s≠0 := by
  intro hz
  exact LFunction_ne_zero_of_one_lt_re χ hs ((detectorEntire_zero_iff χ (by linarith)).mp hz).1

end

section
variable (T : ℝ)

def detectorZeros  :=
  {s | s∈HeckeDetectorZeros.rectangle T ∧ LFunction χ s=0 ∧ ¬(χ.residue=1 ∧ s=1)}

lemma detectorZeros_finite : (detectorZeros χ T).Finite := by
  have ha : AnalyticOnNhd ℂ (detectorEntire χ) Set.univ :=
    Complex.analyticOnNhd_univ_iff_differentiable.mpr (by
        by_cases hχ : χ.residue=1
        · rw [show detectorEntire χ=HeckeOrigin.poleRemoved χ by
              funext s
              simp [detectorEntire,hχ]]
          exact HeckeOrigin.poleRemoved_entire χ
        · rw [detectorEntire_eq_nonprincipal χ hχ]
          exact LFunction_entire_nonprincipal χ hχ)
  have hc := ha.preimage_zero_mem_codiscreteWithin
    (detectorEntire_ne_zero_of_one_lt_re χ (by norm_num : 1<(2:ℂ).re))
    (Set.mem_univ 2) isConnected_univ
  convert (HeckeDetectorZeros.rectangle_compact T).finite_sdiff_of_mem_codiscreteWithin
        (codiscreteWithin_mono (Set.subset_univ (HeckeDetectorZeros.rectangle T)) hc) using 1
  ext s
  by_cases hs : s∈HeckeDetectorZeros.rectangle T
  · simp [detectorZeros,hs,detectorEntire_zero_iff χ (by
        linarith [hs.1])]
  · simp [detectorZeros,hs]

def detectorZeroFinset  := (detectorZeros_finite χ T).toFinset

@[simp] lemma mem_detectorZeroFinset (s : ℂ) :
    s∈detectorZeroFinset χ T ↔ (51/100:ℝ)≤s.re ∧ s.re≤1 ∧ |s.im|≤T ∧
      LFunction χ s=0 ∧ ¬(χ.residue=1 ∧ s=1) := by
  simp only [detectorZeroFinset,Set.Finite.mem_toFinset,detectorZeros,HeckeDetectorZeros.rectangle,Set.mem_ofPred_eq]
  tauto

end

end

variable {ι : Type*} [Fintype ι]

variable (χ : ι→Character) (T : ℝ)

def detectorFamilyZeros  :=
  Finset.univ.biUnion (fun i=>(detectorZeroFinset (χ i) T).image (fun s=>(i,s)))

@[simp] lemma mem_detectorFamilyZeros (i : ι) (s : ℂ) :
    (i,s)∈detectorFamilyZeros χ T ↔ (51/100:ℝ)≤s.re ∧ s.re≤1 ∧ |s.im|≤T ∧
      LFunction (χ i) s=0 ∧ ¬((χ i).residue=1 ∧ s=1) := by
  simp [detectorFamilyZeros]

def detectorRealParts  :=
  insert (51/100) ((detectorFamilyZeros χ T).image (fun p=>p.2.re))

lemma detectorRealParts_nonempty : (detectorRealParts χ T).Nonempty :=
  Finset.insert_nonempty _ _

def detectorMaximum  :=
  (detectorRealParts χ T).max' (detectorRealParts_nonempty χ T)

lemma detectorMaximum_bounds :
    51/100 ≤detectorMaximum χ T ∧ detectorMaximum χ T≤1 := by
  constructor
  · exact Finset.le_max' _ _ (Finset.mem_insert_self _ _)
  · apply Finset.max'_le
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl|hx
    · norm_num
    grind [mem_detectorFamilyZeros]

lemma detector_zero_re_le_maximum (i) {s }
    (hs : 51/100 ≤s.re) (ht : |s.im|≤T) (hz : LFunction (χ i) s=0)
    (hpole : ¬((χ i).residue=1 ∧ s=1)) : s.re≤detectorMaximum χ T := by
  apply Finset.le_max'
  exact Finset.mem_insert_of_mem (Finset.mem_image.mpr
    ⟨(i,s),(mem_detectorFamilyZeros χ T i s).mpr ⟨hs,by
        by_contra hn
        exact LFunction_ne_zero_of_one_lt_re (χ i) (lt_of_not_ge hn) hz,ht,hz,hpole⟩,rfl⟩)

lemma detectorMaximum_attained
    (hmax : 51/100 <detectorMaximum χ T) :
    ∃i s,LFunction (χ i) s=0 ∧ ¬((χ i).residue=1 ∧ s=1) ∧
      |s.im|≤T ∧ s.re=detectorMaximum χ T := by
  have hm := show detectorMaximum χ T∈detectorRealParts χ T from Finset.max'_mem _ _
  rcases Finset.mem_insert.mp hm with hm|hm
  · grind
  grind [mem_detectorFamilyZeros]

lemma detector_nonzero_above_maximum (i) {s }
    (hs : detectorMaximum χ T<s.re) (ht : |s.im|≤T)
    (hpole : ¬((χ i).residue=1 ∧ s=1)) : LFunction (χ i) s≠0 := by
  intro hz
  exact (not_lt_of_ge (detector_zero_re_le_maximum χ T i
    ((detectorMaximum_bounds χ T).1.trans hs.le) ht hz hpole)) hs
