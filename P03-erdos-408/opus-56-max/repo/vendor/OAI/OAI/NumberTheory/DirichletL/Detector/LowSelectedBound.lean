module

public import OAI.NumberTheory.DirichletL.Detector.LowActualReflectedEnergy
public import OAI.NumberTheory.DirichletL.Reflection.LowOriginalEnergy

@[expose] public noncomputable section

namespace OAI

open scoped Classical

namespace SevenEighths.ProbePhysical

open CompletedGauss CanonicalQuadraticSieve CanonicalRowCompletion RayFourExpansion

local notation "O" => ActualEisensteinCubic.O

local notation "Id" => Ideal O

local instance : Fintype Oˣ := @Fintype.ofFinite _ PrimaryIdealUnitReindex.finite_units

theorem low_selected_physical_energy (η) (S : Finset Id)
    (hS : ∀P∈S,P.IsMaximal) (hbad : fixedBadPrimes⊆S)
    (K) (Ck ε) (hCk : 0<Ck) (hε : 0<ε) (hε1 : ε≤1) :
    ∃degree : ℕ,∃C Z₀ : ℝ,0<C ∧ 1<Z₀ ∧
    ∀(Z d ell0 shift : ℝ),Z₀≤Z→0≤d→d≤1/6→0≤ell0→ell0≤1/6-d+ε→|shift|≤ε→
    ∀(R : Finset O),(∀z∈R,z≠0 ∧ elementNorm z≤Ck*Z^(5/6-2*d))→
    ∀(T : Fin K→Finset PrimeIdeal),(∀i P,P∈T i→Supported P.val)→
      (∀i P,P∈T i→P.val∉S)→Pairwise (fun i j=>Disjoint (T i) (T j))→
    ∀(J : Finset (Fin K))(H : SelectedSlot J→ℝ),
      (∀i,1≤H i)→(∀i P,P∈T i.val→(Ideal.absNorm P.val:ℝ)≤H i)→ ∏i,H i ≤Z^ell0→
    ∀(W : Fin K→ℝ→ℂ),(∀i x,‖W i x‖≤1)→∀(Y : Fin K→ℝ)(t : ℝ)(σ : RayRing),
      ∑z∈R,‖lowSelectedInverseRow Finset.univ
        (lowSelectedWeight η (fun i=>canonicalSlotSupport (T i)) J W Y t)
        η S hS (lowSelectedIdeal (fun i=>canonicalSlotSupport (T i)) J) (Z^(1+ell0+shift)) t σ z‖^2 ≤
        C*(1+‖t‖)^degree*Z^(5/6-2*d +507*ε) := by
  obtain ⟨degree,C,Z₀,hC,hZ₀,he⟩ := InverseReflectedPhase.low_original_completed_energy
    (lowReflectionPeriod η S hS) (lowBaseModulus_ne_zero η _ _ (calibrationForSet S hS).generator_ne_zero _)
    (1:Id) squarefree_one (lowReflectionMask η S hS) (mul_ne_zero (calibrationForSet S hS).generator_ne_zero (ConcretePrimeRowBridge.idealGenerator_ne_zero _ (by
            unfold lowPeriodIdeal
            apply mul_ne_zero
            · exact lowBaseModulus_ne_zero η _ _ (calibrationForSet S hS).generator_ne_zero _
            simp)))
    (lowReflectionMask_bad η S hS hbad).1 (lowReflectionMask_bad η S hS hbad).2
    (show lowPeriodIdeal η S hS∣Ideal.span {lowReflectionMask η S hS} by
        rw [lowReflectionMask,←Ideal.span_singleton_mul_span_singleton,lowTruePeriodGenerator_span]
        simp) (by
        intro P hP
        rw [mul_one,lowReflectionMask,←Ideal.span_singleton_mul_span_singleton,calibrationForSet_span]
        exact dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem (fun P=>P) (hbad hP)) _)
    (1/2) 2 (by norm_num) gaussianFixedWindow (by
        intro y hy
        constructor
        · by_contra h; exact hy (gaussianFixedWindow_small y (le_of_lt (lt_of_not_ge h)))
        · by_contra h; exact hy (gaussianFixedWindow_large y (le_of_lt (lt_of_not_ge h)))) gaussianFixedWindow_contDiff
    Ck ε hCk hε hε1 K
  let C0 := (lowCorrectionEnergy+1)*((Fintype.card RayCharacter:ℝ)+1)*6*C
  have hC0 : 0<C0 := by have hh := lowCorrectionEnergy_nonneg;positivity
  refine ⟨degree,C0,Z₀,hC0,hZ₀,?_⟩
  intro Z d ell0 shift hZ hd hd1 hell hellcap hshift R hR T hT hout hdis J H hH1 hH hprod W hW Y t σ
  let L := fun i : SelectedSlot J=>lowPrimeIdealList (lowPeriodPrimeList η S hS (T i.val))
  have hLP (i : SelectedSlot J) : lowPeriodPrimeList η S hS (T i.val)⊆T i.val := Finset.filter_subset _ _
  have hLS (i : SelectedSlot J) : ∀P∈lowPeriodPrimeList η S hS (T i.val),Supported P.val :=
    fun P hP=>hT i.val P (hLP i hP)
  have hlists : Pairwise (fun i j=>Disjoint (L i) (L j)) :=
    by
        intro i j hij
        apply Finset.disjoint_left.mpr
        intro I hI hJ
        obtain ⟨P,hP,hPI⟩ := Finset.mem_image.mp hI
        obtain ⟨Q,hQ,hQI⟩ := Finset.mem_image.mp hJ
        exact Finset.disjoint_left.mp ((lowPeriodPrimeList_disjoint η S hS _ (fun i j hij=>hdis (fun h=>hij (Subtype.ext h)))) hij) hP ((show P=Q by grind).symm ▸ hQ)
  have hparents : ∀I∈lowIdealRows R,I≠0 ∧ (Ideal.absNorm I:ℝ)≤Ck*Z^(5/6-2*d) :=
    fun I hI=>⟨by
        obtain ⟨m,hm,rfl⟩ := Finset.mem_image.mp hI
        exact Ideal.span_singleton_eq_bot.not.mpr ((fun z hz=>(hR z hz).1) m hm),
      by
          obtain ⟨m,hm,rfl⟩ := Finset.mem_image.mp hI
          exact (fun z hz=>(hR z hz).2) m hm⟩
  have hcard : Fintype.card (SelectedSlot J)≤K := by
    simpa only [Fintype.card_coe,Finset.card_univ,Fintype.card_fin] using
      Finset.card_le_card (Finset.subset_univ (Finset.univ\J))
  have hrow (χ : RayCharacter) (u : Oˣ) :
      ∑I∈lowIdealRows R,‖lowActualIdealPolynomial L
        (fun i I=>lowSingleSlotWeight η (W i.val) (Y i.val) t (primaryGenerator I))
        (rowTwist (physicalRayPeriodicBase η S hS σ χ) (lowReflectionMask η S hS)
          (ConcretePrimeRowBridge.idealGenerator (1:Id)) (u.val*ConcretePrimeRowBridge.idealGenerator I))
        (CompletedHeight.normTwistedSource gaussianFixedWindow t) (Z^(1+ell0+shift))‖^2 ≤
          C*(1+‖t‖)^degree*Z^(5/6-2*d +507*ε) := by
    convert he Z d ell0 shift hZ hd hd1 hell hellcap hshift (lowIdealRows R) hparents hcard L H
      hlists (fun i=>lowPrimeIdealList_maximal _)
      (fun i P hP=>(lowPrimeIdealList_good_odd _ (hLS i) P hP).1)
      (fun i=>lowPrimeIdealList_prime _)
      (fun i P hP=>(lowPrimeIdealList_good_odd _ (hLS i) P hP).2)
      hH1 (fun i=>lowPrimeIdealList_norm _ _ (fun P hP=>hH i P (hLP i hP))) hprod
      (physicalRayPeriodicBase η S hS σ χ) (lowReflectionPeriod_actual η S hS σ χ).2
      (lowReflectionPeriod_actual η S hS σ χ).1 u t
      (fun i P=>lowSingleSlotWeight η (W i.val) (Y i.val) t (primaryGenerator P.val))
      (fun i P=>(lowSingleSlotWeight_norm η (W i.val) (Y i.val) t _).trans ((hW i.val) _)) using 1
    apply Finset.sum_congr rfl
    intro I hI
    congr 2
    unfold lowActualIdealPolynomial
    congr 1
    ext p
    simp
  apply (show ∑z∈R,‖lowSelectedInverseRow Finset.univ (lowSelectedWeight η (fun i=>canonicalSlotSupport (T i)) J W Y t) η S hS (lowSelectedIdeal (fun i=>canonicalSlotSupport (T i)) J) (Z^(1+ell0+shift)) t σ z‖^2 ≤ lowCorrectionEnergy*∑χ : RayCharacter,∑u : Oˣ,∑I∈lowIdealRows R, ‖lowActualIdealPolynomial (fun i : SelectedSlot J=>lowPrimeIdealList (lowPeriodPrimeList η S hS (T i.val))) (fun i I=>lowSingleSlotWeight η (W i.val) (Y i.val) t (primaryGenerator I)) (rowTwist (physicalRayPeriodicBase η S hS σ χ) (lowReflectionMask η S hS) (ConcretePrimeRowBridge.idealGenerator (1:Id)) (u.val*ConcretePrimeRowBridge.idealGenerator I)) (CompletedHeight.normTwistedSource gaussianFixedWindow t) (Z^(1+ell0+shift))‖^2 by
      simp_rw [lowSelectedInverseRow_actual_ideal η S hS hbad T hT hout hdis J W Y (Z^(1+ell0+shift)) t σ]
      apply (fixed_correction_energy R ProbeCompleted.correctionCoeff _).trans
      apply mul_le_mul_of_nonneg_left _ lowCorrectionEnergy_nonneg
      apply Finset.sum_le_sum
      intro χ hχ
      exact low_element_rowTwist_energy R (fun z hz=>(hR z hz).1) (physicalRayPeriodicBase η S hS σ χ)
        (lowReflectionMask η S hS) (fun Ψ=>lowActualIdealPolynomial
          (fun i : SelectedSlot J=>lowPrimeIdealList (lowPeriodPrimeList η S hS (T i.val)))
          (fun i I=>lowSingleSlotWeight η (W i.val) (Y i.val) t (primaryGenerator I)) Ψ
          (CompletedHeight.normTwistedSource gaussianFixedWindow t) (Z^(1+ell0+shift)))).trans
  have hh := Finset.sum_le_sum (fun χ (_ : χ∈Finset.univ)=>
    Finset.sum_le_sum (fun u (_ : u∈Finset.univ)=>hrow χ u))
  have hm := mul_le_mul_of_nonneg_left hh lowCorrectionEnergy_nonneg
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul, by simpa  using PrimaryIdealUnitReindex.card_units_eq_six] at hm
  simp only [Nat.cast_ofNat,Real.norm_eq_abs] at hm ⊢
  apply hm.trans
  dsimp [C0]
  have hc0 := lowCorrectionEnergy_nonneg
  have hzpos : 0≤Z^(5/6-2*d +507*ε) := Real.rpow_nonneg (le_trans zero_le_one (hZ₀.le.trans hZ)) _
  calc
    _= lowCorrectionEnergy*(Fintype.card RayCharacter:ℝ)*6*C *(1+|t|)^degree*
        Z^(5/6-2*d +507*ε) := by ring
    _≤_ := by gcongr <;> linarith
