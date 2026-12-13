module

public import OAI.NumberTheory.DirichletL.Reflection.LowOriginalEnergy
public import OAI.NumberTheory.DirichletL.Detector.LowUnselectedMass
public import OAI.NumberTheory.DirichletL.Detector.LowRemoteMass

@[expose] public noncomputable section

namespace OAI.SevenEighths.ProbePhysical
open scoped Classical ContDiff
open CompletedGauss CanonicalQuadraticSieve CanonicalRowCompletion RayFourExpansion

local instance : Fintype Eisˣ := @Fintype.ofFinite _ PrimaryIdealUnitReindex.finite_units

lemma gaussianFixedWindow_support : Function.support gaussianFixedWindow⊆Set.Icc (1/2:ℝ) 2 := by
  intro y hy
  constructor
  · by_contra h; exact hy <| gaussianFixedWindow_small y <| le_of_lt <| lt_of_not_ge h
  · by_contra h; exact hy <| gaussianFixedWindow_large y <| le_of_lt <| lt_of_not_ge h

section
variable (η : HeckeFamily.Character) (S : EisIdeals) (hS : ∀P∈S,P.IsMaximal)
  (hbad : fixedBadPrimes⊆S)
include hbad

lemma lowReflectionMask_bad_ideals :
    ∀P∈fixedBadPrimes,P∣⟮lowReflectionMask η S hS⟯*(1:EisIdeal) := by
  intro P hP
  rw [mul_one,lowReflectionMask,←Ideal.span_singleton_mul_span_singleton,calibrationForSet_span]
  exact dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem (fun P =>P) <| hbad hP) _

theorem low_selected_physical_energy
    (K : ℕ) (Ck ε : ℝ) (hCk : 0<Ck) (hε : 0<ε) (hε1 : ε≤1) :
    ∃degree : ℕ,∃C Z₀ : ℝ,0<C ∧ 1<Z₀ ∧
    ∀(Z d ell0 shift : ℝ),Z₀≤Z→0≤d→d≤1/6→0≤ell0→ell0≤1/6-d+ε→|shift|≤ε→
    ∀(R : Finset Eis),(∀z∈R,z≠0 ∧ elementNorm z≤Ck*Z^(5/6-2*d))→
    ∀(T : Fin K→Finset PrimeIdeal),(∀i P,P∈T i→Supported P.val)→
      (∀i P,P∈T i→P.val∉S)→Pairwise (fun i j=>Disjoint (T i) <| T j)→
    ∀(J : Finset <| Fin K)(H : SelectedSlot J→ℝ),
      (∀i,1≤H i)→(∀i P,P∈T i.val→𝒩 P.val≤H i)→(∏i,H i)≤Z^ell0→
    ∀(W : Fin K→ℝ→ℂ),(∀i x,‖W i x‖≤1)→∀(Y : Fin K→ℝ)(t : ℝ)(σ : RayRing),
      (∑z∈R,‖lowSelectedInverseRow Finset.univ
        (lowSelectedWeight η (fun i=>canonicalSlotSupport <| T i) J W Y t)
        η S hS (lowSelectedIdeal (fun i=>canonicalSlotSupport <| T i) J) (Z^(1+ell0+shift)) t σ z‖^2)≤
        C*(1+‖t‖)^degree*Z^(5/6-2*d+507*ε) := by
  obtain ⟨degree,C,Z₀,hC,hZ₀,he⟩ := InverseReflectedPhase.low_original_completed_energy
    (lowReflectionPeriod η S hS) (lowReflectionPeriod_ne_zero η S hS)
    (1:EisIdeal) squarefree_one (lowReflectionMask η S hS) (lowReflectionMask_ne_zero η S hS)
    (lowReflectionMask_bad η S hS hbad).1 (lowReflectionMask_bad η S hS hbad).2
    (lowReflectionMask_period η S hS) (lowReflectionMask_bad_ideals η S hS hbad)
    (1/2) 2 (by norm_num) gaussianFixedWindow gaussianFixedWindow_support gaussianFixedWindow_contDiff
    Ck ε hCk hε hε1 K
  let C0 := (lowCorrectionEnergy+1)*((Fintype.card RayCharacter:ℝ)+1)*6*C
  refine ⟨degree,C0,Z₀,by have hh := lowCorrectionEnergy_nonneg;dsimp [C0];positivity,hZ₀,?_⟩
  intro Z d ell0 shift hZ hd hd1 hell hellcap hshift R hR T hT hout hdis J H hH1 hH hprod W hW Y t σ
  let L := fun i : SelectedSlot J=>lowPrimeIdealList <| lowPeriodPrimeList η S hS <| T i.val
  have hLP (i : SelectedSlot J) : lowPeriodPrimeList η S hS (T i.val)⊆T i.val := Finset.filter_subset _ _
  have hLS (i : SelectedSlot J) : ∀P∈lowPeriodPrimeList η S hS <| T i.val,Supported P.val :=
    fun P hP=>hT i.val P <| hLP i hP
  have hlists : Pairwise fun i j=>Disjoint (L i) <| L j :=
    lowPrimeIdealList_disjoint _ <| lowPeriodPrimeList_disjoint η S hS _
      fun i j hij=>hdis fun h=>hij <| Subtype.ext h
  have hparents : ∀I∈lowIdealRows R,I≠0 ∧ 𝒩 I≤Ck*Z^(5/6-2*d) :=
    fun I hI=>⟨lowIdealRows_nonzero R (fun z hz=>hR z hz |>.1) I hI,
      lowIdealRows_norm_bound R _ (fun z hz=>hR z hz |>.2) I hI⟩
  have hcard : Fintype.card (SelectedSlot J)≤K := by
    simpa only [Fintype.card_coe,Finset.card_univ,Fintype.card_fin] using
      Finset.card_le_card <| Finset.subset_univ (Finset.univ\J)
  have hrow (χ : RayCharacter) (u : Eisˣ) :
      (∑I∈lowIdealRows R,‖lowActualIdealPolynomial L
        (fun i I=>lowSingleSlotWeight η (W i.val) (Y i.val) t <| primaryGenerator I)
        (rowTwist (physicalRayPeriodicBase η S hS σ χ) (lowReflectionMask η S hS)
          (ConcretePrimeRowBridge.idealGenerator (1:EisIdeal)) <| u.val*ConcretePrimeRowBridge.idealGenerator I)
        (CompletedHeight.normTwistedSource gaussianFixedWindow t) <| Z^(1+ell0+shift)‖^2)≤
          C*(1+‖t‖)^degree*Z^(5/6-2*d+507*ε) := by
    convert he Z d ell0 shift hZ hd hd1 hell hellcap hshift (lowIdealRows R) hparents hcard L H
      hlists (fun i=>lowPrimeIdealList_maximal _)
      (fun i P hP=>lowPrimeIdealList_good_odd _ (hLS i) P hP |>.1)
      (fun i=>lowPrimeIdealList_prime _)
      (fun i P hP=>lowPrimeIdealList_good_odd _ (hLS i) P hP |>.2)
      hH1 (fun i=>lowPrimeIdealList_norm _ _ fun P hP=>hH i P <| hLP i hP) hprod
      (physicalRayPeriodicBase η S hS σ χ) (lowReflectionPeriod_actual η S hS σ χ).2
      (lowReflectionPeriod_actual η S hS σ χ).1 u t
      (fun i P=>lowSingleSlotWeight η (W i.val) (Y i.val) t <| primaryGenerator P.val)
      fun i P=>low_actual_ideal_weight_bound η (W i.val) (hW i.val) (Y i.val) t P.val using 1
    apply Finset.sum_congr rfl
    intro I hI
    congr 2
    unfold lowActualIdealPolynomial
    congr 1
    ext p
    simp
  apply lowSelectedInverseRow_actual_reflected_energy η S hS hbad T hT hout hdis J W Y
    (Z^(1+ell0+shift)) t σ R (fun z hz=>hR z hz |>.1) |>.trans
  have hm := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun χ (_ : χ∈(Finset.univ:Finset RayCharacter))=>
    Finset.sum_le_sum fun u (_ : u∈(Finset.univ:Finset Eisˣ))=>hrow χ u) lowCorrectionEnergy_nonneg
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,low_unit_card] at hm
  simp only [Nat.cast_ofNat,Real.norm_eq_abs] at hm ⊢
  apply hm.trans
  dsimp [C0]
  have hc0 := lowCorrectionEnergy_nonneg
  have hzpos : 0≤Z^(5/6-2*d+507*ε) := Real.rpow_nonneg (le_trans zero_le_one <| hZ₀.le.trans hZ) _
  calc
    _=lowCorrectionEnergy*(Fintype.card RayCharacter:ℝ)*6*C*(1+|t|)^degree*
        Z^(5/6-2*d+507*ε) := by ring
    _≤_ := by gcongr <;> linarith

variable {K : ℕ} (ell : Fin K→ℝ) (hell : ∀i,0≤ell i) (hsum : ∑i,ell i≤1/6)
include hell hsum

theorem low_selected_nominal_energy
    (Ck b ε : ℝ) (hCk : 0<Ck) (hε : 0<ε) (hε1 : ε≤1) :
    ∃degree : ℕ,∃C : ℝ,0<C ∧ ∀ᶠZ : ℝ in Filter.atTop,1<Z ∧
    ∀(T : Fin K→Finset PrimeIdeal),(∀i P,P∈T i→Supported P.val)→
      (∀i P,P∈T i→P.val∉S)→Pairwise (fun i j=>Disjoint (T i) <| T j)→
      (∀i P,P∈T i→𝒩 P.val≤b*Z^ell i)→
    ∀(J : Finset <| Fin K)(R : Finset Eis),
      (∀z∈R,z≠0 ∧ elementNorm z≤Ck*Z^(5/6-2*lowUnselectedLength ell J))→
    ∀X : ℝ,0<X→Z^(1+lowSelectedLength ell J-ε/2)≤X→X≤Z^(1+lowSelectedLength ell J+ε/2)→
    ∀(W : Fin K→ℝ→ℂ),(∀i x,‖W i x‖≤1)→∀(Y : Fin K→ℝ)(t : ℝ)(σ : RayRing),
      (∑z∈R,‖lowSelectedInverseRow Finset.univ
        (lowSelectedWeight η (fun i=>canonicalSlotSupport <| T i) J W Y t)
        η S hS (lowSelectedIdeal (fun i=>canonicalSlotSupport <| T i) J) X t σ z‖^2)≤
        C*(1+‖t‖)^degree*Z^(5/6-2*lowUnselectedLength ell J+507*ε) := by
  obtain ⟨degree,C,Z₀,hC,hZ₀,he⟩ := low_selected_physical_energy η S hS hbad K Ck ε hCk hε hε1
  refine ⟨degree,C,hC,?_⟩
  filter_upwards [eventually_low_selected_caps ell hell b ε hε,Filter.eventually_ge_atTop Z₀] with Z hc hZ
  refine ⟨hc.1,?_⟩
  intro T hT hout hdis hnorm J R hR X hX hXlo hXhi W hW Y t σ
  obtain ⟨hd,hd1,hs,hscap⟩ := lowLength_bounds ell hell hsum J
  rw [←lowCentralShift_scale Z X (lowSelectedLength ell J+ε/2) hc.1 hX]
  apply he Z (lowUnselectedLength ell J) (lowSelectedLength ell J+ε/2)
    (lowCentralShift Z X <| lowSelectedLength ell J+ε/2) hZ hd hd1 (by linarith) (by linarith)
    (lowCentralShift_bound Z X (lowSelectedLength ell J) ε hc.1 hX hε.le hXlo hXhi)
    R hR T hT hout hdis J (fun i=>max 1 <| b*Z^ell i.val)
    (fun i=>le_max_left _ _)
    (fun i P hP=>hnorm i.val P hP |>.trans <| le_max_right _ _) (hc.2 J) W hW Y t σ

theorem low_physical_inverse_normalized
    (a b aCut bCut ε : ℝ) (ha : 0<a) (haCut : 0<aCut) (hbCut : 0<bCut)
    (hε : 0<ε) (hε1 : ε≤1) :
    ∃degree : ℕ,∃C : ℝ,0<C ∧ ∀ᶠZ : ℝ in Filter.atTop,1<Z ∧
    ∀(T : Fin K→Finset PrimeIdeal),(∀i P,P∈T i→Supported P.val)→
      (∀i P,P∈T i→P.val∉S)→Pairwise (fun i j=>Disjoint (T i) <| T j)→
      (∀i P,P∈T i→a*Z^ell i≤𝒩 P.val ∧ 𝒩 P.val≤b*Z^ell i)→
    ∀(J : Finset <| Fin K)(p : LowUnselectedTuple (fun i=>canonicalSlotSupport <| T i) J),
    ∀X : ℝ,0<X→Z^(1+lowSelectedLength ell J-ε/2)≤X→X≤Z^(1+lowSelectedLength ell J+ε/2)→
    ∀(W : Fin K→ℝ→ℂ),(∀i x,‖W i x‖≤1)→∀t : ℝ,
      let L := elementNorm <| ∏i : J,(p i).val
      let Q := lowPhysicalScale (calibrationForSet S hS) (Z ^ᵣ (17/48)/L) <| Z ^ᵣ (23/48)/L
      ∀(hX0 : 0<Z ^ᵣ (17/48)/L)(hY0 : 0<Z ^ᵣ (23/48)/L),
      (Real.sqrt Q)⁻¹/(2*Real.pi)*
        lowInverseMass (calibrationForSet S hS) aCut bCut haCut hbCut
          (Z ^ᵣ (17/48)/L) (Z ^ᵣ (23/48)/L) hX0 hY0
          (lowSelectedInverseRow Finset.univ
            (lowSelectedWeight η (fun i=>canonicalSlotSupport <| T i) J W (fun i=>Z^ell i) t)
            η S hS (lowSelectedIdeal (fun i=>canonicalSlotSupport <| T i) J) X t)≤
        C*(1+‖t‖)^degree*Z^(507*ε/2) := by
  let q := elementNorm (calibrationForSet S hS).generator
  let c := min 1 a^K
  let B := max 1 b^K
  have hq : 0<q := calibration_elementNorm_pos _
  have hc : 0<c := by dsimp [c];positivity
  have hB : 0<B := by dsimp [B];positivity
  let Ck := 2*bCut*(q/c^2)
  obtain ⟨degree,C,ZC,hbound⟩ := low_selected_nominal_energy η S hS hbad ell hell hsum Ck b ε (by dsimp [Ck];positivity) hε hε1
  let C0 := ((Fintype.card RayRing:ℝ)+1)*Real.sqrt (C*B^2/q)/(2*Real.pi)
  refine ⟨degree,C0,by dsimp [C0];positivity,?_⟩
  filter_upwards [hbound] with Z hZ
  refine ⟨hZ.1,?_⟩
  intro T hT hout hdis hnorm J p X hX hXlo hXhi W hW t
  dsimp only
  let L := elementNorm <| ∏i : J,(p i).val
  let Q := lowPhysicalScale (calibrationForSet S hS) (Z ^ᵣ (17/48)/L) <| Z ^ᵣ (23/48)/L
  intro hX0 hY0
  have hz := lt_trans zero_lt_one hZ.1
  have hL := lowUnselectedProduct_norm_pos _
    (fun i n hn=>canonicalSlotSupport_nonzero _ (hT i) n hn) J p
  have hnormE (i : Fin K) (n : Eis) (hn : n∈canonicalSlotSupport (T i)) :
      a*Z^ell i≤elementNorm n ∧ elementNorm n≤b*Z^ell i := by
    obtain ⟨P,hP,rfl⟩ := Finset.mem_image.mp hn
    rw [primaryTuple_norm P <| hT i P hP]
    exact hnorm i P hP
  have hLlo :=
    lowUnselectedProduct_norm_lower ell a Z ha hz _ (fun i n hn=>hnormE i n hn |>.1) J p
  have hLhi :=
    lowUnselectedProduct_norm_upper_nominal ell b Z hz _ (fun i n hn=>hnormE i n hn |>.2) J p
  have hQ : 0<Q := lowPhysicalScale_pos _ _ _ hX0 hY0
  let R := lowNumeratorRows aCut bCut haCut hbCut Q hQ
  let row := lowSelectedInverseRow Finset.univ
    (lowSelectedWeight η (fun i=>canonicalSlotSupport <| T i) J W (fun i=>Z^ell i) t)
    η S hS (lowSelectedIdeal (fun i=>canonicalSlotSupport <| T i) J) X t
  have he (σ : RayRing) : (∑z∈R,‖row σ z‖^2)≤
      C*(1+‖t‖)^degree*Z^(5/6-2*lowUnselectedLength ell J+507*ε) :=
    hZ.2 T hT hout hdis (fun i P hP=>hnorm i P hP |>.2) J R (by
      intro z hzR
      refine ⟨lowNumeratorRows_nonzero aCut bCut haCut hbCut Q hQ z hzR,?_⟩
      apply lowNumeratorRows_norm_bound aCut bCut haCut hbCut Q hQ z hzR |>.trans
      have hh := mul_le_mul_of_nonneg_left
        (lowPhysicalScale_nominal_bound (calibrationForSet S hS) Z L c (lowUnselectedLength ell J) hz hc hLlo)
        <| show 0≤2*bCut by positivity
      simpa only [Ck,mul_assoc] using hh) X hX hXlo hXhi W hW (fun i=>Z^ell i) t σ
  have hn (σ : RayRing) : Real.sqrt (∑z∈R,‖row σ z‖^2)/Real.sqrt Q≤
      Real.sqrt (C*B^2/q)*(1+‖t‖)^degree*Z^(507*ε/2) := by
    dsimp only [Q]
    rw [lowPhysicalScale_source _ Z L hz]
    exact low_inverse_sqrt_normalized q C B Z L (lowUnselectedLength ell J) (507*ε) (1+‖t‖)
      (∑z∈R,‖row σ z‖^2) degree hq ZC.le hB.le hz hL (le_add_of_nonneg_right <| norm_nonneg t)
      (Finset.sum_nonneg fun _ _=>sq_nonneg _) (he σ) hLhi
  change (Real.sqrt Q)⁻¹/(2*Real.pi)*(∑σ : RayRing,Real.sqrt (∑z∈R,‖row σ z‖^2))≤_
  calc
    _=(∑σ : RayRing,Real.sqrt (∑z∈R,‖row σ z‖^2)/Real.sqrt Q)/(2*Real.pi) := by
      rw [←Finset.sum_div]
      ring
    _≤_ :=
      div_le_div_of_nonneg_right (Finset.sum_le_sum fun σ _=>hn σ) <| by positivity
    _≤_ := by
      simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
      dsimp [C0]
      calc
        _=(Fintype.card RayRing:ℝ)*Real.sqrt (C*B^2/q)/(2*Real.pi)*(1+|t|)^degree*Z^(507*ε/2) := by ring
        _≤_ := by gcongr ; linarith

end

lemma low_compensated_sqrt_factor (q L : ℝ) (hq : 0≤q) (hL : 0<L) :
    Real.sqrt (3*q/L)=Real.sqrt (3*q)*L^(-(1/2:ℝ)) := by
  rw [Real.sqrt_div <| by positivity]
  simp only [div_eq_mul_inv,Real.sqrt_eq_rpow,Real.rpow_neg hL.le]

theorem low_central_compensated_tuple (η : HeckeFamily.Character) (S : EisIdeals)
    (hS : ∀P∈S,P.IsMaximal) (hbad : fixedBadPrimes⊆S)
    {K : ℕ} (ell : Fin K→ℝ) (hell : ∀i,0≤ell i) (hsum : ∑i,ell i≤1/6)
    (a b ε : ℝ) (ha : 0<a) (hε : 0<ε) (hε1 : ε<1)
    (W0 W1 : ℝ→ℂ) (a0 b0 a1 b1 M : ℝ) (ha0 : 0<a0) (ha1 : 0<a1)
    (hab1 : a1<b1) (hM : 0≤M)
    (hW0 : Function.support W0⊆Set.Icc a0 b0) (hW1 : Function.support W1⊆Set.Icc a1 b1)
    (hW0s : ContDiff ℝ ∞ W0) (hW1s : ContDiff ℝ ∞ W1) (hWM : ∀x,‖W1 x‖≤M) :
    ∃degree : ℕ,∃C : ℝ,0<C ∧ ∀ᶠZ : ℝ in Filter.atTop,1<Z ∧
    ∀(T : Fin K→Finset PrimeIdeal),(∀i P,P∈T i→Supported P.val)→
      (∀i P,P∈T i→P.val∉S)→Pairwise (fun i j=>Disjoint (T i) <| T j)→
      (∀i P,P∈T i→a*Z^ell i≤𝒩 P.val ∧ 𝒩 P.val≤b*Z^ell i)→
    ∀(J : Finset <| Fin K)(X : ℝ),0<X→
      Z^(1+lowSelectedLength ell J-ε/2)≤X→X≤Z^(1+lowSelectedLength ell J+ε/2)→
    ∀(W : Fin K→ℝ→ℂ),(∀i x,‖W i x‖≤1)→∀t : ℝ,
      ‖∑p : ∀i,canonicalSlotSupport <| T i,
        compensationSubsetWeight η W (fun i=>Z^ell i) (fun i=>p i |>.val) J*
          compensationRowTest η (calibrationForSet S hS) W0 W1 (fun i=>p i |>.val) J
            (Z ^ᵣ (17/48)) (Z ^ᵣ (23/48)) X t*
          selectedSlotFactor W (fun i=>Z^ell i) (fun i=>p i |>.val) J t‖≤
        C*(1+‖t‖)^degree*Z^(3/16+254*ε) := by
  obtain ⟨Cg,hCg,hgram⟩ := compensation_tuple_actual_gram ε hε hε1 W0 W1
    a0 b0 a1 b1 M ha0 ha1 hab1 hM hW0 hW1 hW0s hW1s hWM S hS hbad
  obtain ⟨degree,Ci,hCi,hinverse⟩ := low_physical_inverse_normalized η S hS hbad ell hell hsum
    a b (a0*a1) (max 1 <| b0*b1) ε ha (mul_pos ha0 ha1)
    (lt_of_lt_of_le zero_lt_one <| le_max_left _ _) hε hε1.le
  obtain ⟨Cu,hCu,hmass⟩ := lowUnselectedMass_bound K 1 <| by norm_num
  let q := elementNorm (calibrationForSet S hS).generator
  have hq : 0<q := calibration_elementNorm_pos _
  let C0 := Cg*Ci*Real.sqrt (3*q)*Cu
  refine ⟨degree,C0,by dsimp [C0];positivity,?_⟩
  filter_upwards [hinverse,eventually_original_slot_scales (calibrationForSet S hS)
    ell hell hsum (max 1 b) (le_max_left _ _)] with Z hInv hScale
  refine ⟨hInv.1,?_⟩
  intro T hT hout hdis hnorm J X hX hXlo hXhi W hW t
  let slots := fun i=>canonicalSlotSupport <| T i
  let Yp := fun i=>Z^ell i
  have hz := lt_trans zero_lt_one hInv.1
  have hslots := fun i=>canonicalSlotSupport_nonzero _ <| hT i
  have hs := hScale.2 slots hslots (by
    intro i n hn
    obtain ⟨P,hP,rfl⟩ := Finset.mem_image.mp hn
    rw [primaryTuple_norm P <| hT i P hP]
    exact hnorm i P hP |>.2.trans <| mul_le_mul_of_nonneg_right (le_max_right _ _) <| by positivity) J
  have hg := hgram K η slots hslots J W Yp (Z ^ᵣ (17/48)) (Z ^ᵣ (23/48)) X t
    (by positivity) (by positivity) hX (fun p=>hs p |>.1) fun p=>hs p |>.2.1
  apply hg.trans
  let G := Z ^ᵣ (3/16+23/96*ε)
  let V := Ci*(1+‖t‖)^degree*Z^(507*ε/2)
  have hGV : G*V≤Ci*(1+‖t‖)^degree*Z^(3/16+254*ε) := by
    dsimp only [G,V]
    calc
      _=Ci*(1+‖t‖)^degree*(Z ^ᵣ (3/16+23/96*ε)*Z^(507*ε/2)) := by ring
      _≤_ := by
        rw [←Real.rpow_add hz]
        apply mul_le_mul_of_nonneg_left _ <| by positivity
        exact Real.rpow_le_rpow_of_exponent_le hInv.1.le <| by linarith
  have hterm (p : LowUnselectedTuple slots J) :
      let L := elementNorm <| ∏i : J,(p i).val
      let Q := lowPhysicalScale (calibrationForSet S hS) (Z ^ᵣ (17/48)/L) <| Z ^ᵣ (23/48)/L
      ‖lowUnselectedWeight slots J W Yp p‖*((Real.sqrt Q)⁻¹/(2*Real.pi))*
        lowGramFactor (calibrationForSet S hS) (Z ^ᵣ (17/48)/L) (Z ^ᵣ (23/48)/L) ε*
        lowInverseMass (calibrationForSet S hS) (a0*a1) (max 1 <| b0*b1) (mul_pos ha0 ha1)
          (lt_of_lt_of_le zero_lt_one <| le_max_left _ _)
          (Z ^ᵣ (17/48)/L) (Z ^ᵣ (23/48)/L)
          (div_pos (by positivity) <| lowUnselectedProduct_norm_pos slots hslots J p)
          (div_pos (by positivity) <| lowUnselectedProduct_norm_pos slots hslots J p)
          (lowSelectedInverseRow Finset.univ (lowSelectedWeight η slots J W Yp t)
            η S hS (lowSelectedIdeal slots J) X t)≤
      Ci*Real.sqrt (3*q)*(1+‖t‖)^degree*Z^(3/16+254*ε)*
        (‖lowUnselectedWeight slots J W Yp p‖*L^(-(1/2:ℝ))) := by
    dsimp only
    let L := elementNorm <| ∏i : J,(p i).val
    let Q := lowPhysicalScale (calibrationForSet S hS) (Z ^ᵣ (17/48)/L) <| Z ^ᵣ (23/48)/L
    have hL := lowUnselectedProduct_norm_pos slots hslots J p
    have hgb := hs p |>.2.2 ε hε.le
    have hib := hInv.2 T hT hout hdis hnorm J p X hX hXlo hXhi W hW t
      (div_pos (by positivity) hL) <| div_pos (by positivity) hL
    have hgn : 0≤lowGramFactor (calibrationForSet S hS) (Z ^ᵣ (17/48)/L) (Z ^ᵣ (23/48)/L) ε := Real.sqrt_nonneg _
    have hh := mul_le_mul_of_nonneg_left hib
      <| mul_nonneg (norm_nonneg <| lowUnselectedWeight slots J W Yp p) hgn
    have hh2 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hgb <| norm_nonneg <| lowUnselectedWeight slots J W Yp p)
      <| show 0≤V by positivity
    calc
      _=‖lowUnselectedWeight slots J W Yp p‖*
        lowGramFactor (calibrationForSet S hS) (Z ^ᵣ (17/48)/L) (Z ^ᵣ (23/48)/L) ε*
        (Real.sqrt Q)⁻¹/(2*Real.pi)*
        lowInverseMass (calibrationForSet S hS) (a0*a1) (max 1 <| b0*b1) (mul_pos ha0 ha1)
          (lt_of_lt_of_le zero_lt_one <| le_max_left _ _) (Z ^ᵣ (17/48)/L) (Z ^ᵣ (23/48)/L)
          (div_pos (by positivity) hL) (div_pos (by positivity) hL)
          (lowSelectedInverseRow Finset.univ (lowSelectedWeight η slots J W Yp t) η S hS (lowSelectedIdeal slots J) X t) := by ring
      _≤‖lowUnselectedWeight slots J W Yp p‖*Real.sqrt (3*q/L)*(G*V) := by
        have hh3 := hh.trans hh2
        simp only [G,V,div_eq_mul_inv,mul_assoc] at hh3 ⊢
        convert hh3 using 1 ; congr 7
      _ ≤ _ := le_of_le_of_eq (mul_le_mul_of_nonneg_left hGV <| by positivity) <| by rw [low_compensated_sqrt_factor q L hq.le hL];ring
  apply mul_le_mul_of_nonneg_left (Finset.sum_le_sum (s:=Finset.univ) fun p _=>hterm p) hCg.le |>.trans
  rw [←Finset.mul_sum]
  have hm := hmass T hT J W Yp hW
  calc
    _≤Cg*(Ci*Real.sqrt (3*q)*(1+‖t‖)^degree*Z^(3/16+254*ε)*Cu) := by gcongr
    _=_ := by ring

open MeasureTheory

section
variable {K : ℕ} (η : HeckeFamily.Character) (C : CalibrationData) (W0 W1 : ℝ→ℂ)
  (slots : Fin K→Finset Eis) (W : Fin K→ℝ→ℂ) (Yp : Fin K→ℝ) (J : Finset <| Fin K)

section
variable (X Y U R : ℝ) (V : 𝒮ℂ) (hV : HasCompactSupport (V:ℝ→ℂ))

def lowCommonDyad : ℂ :=
  ∫t : ℝ,(∑p : ∀i,slots i,compensationSubsetWeight η W Yp (fun i=>p i |>.val) J*
    compensationRowTest η C W0 W1 (fun i=>p i |>.val) J X Y U t*
      selectedSlotFactor W Yp (fun i=>p i |>.val) J t)*gaussianJointDensity V hV (U/R) t

lemma lowCommonDyad_eq_family :
    lowCommonDyad η C W0 W1 slots W Yp J X Y U R V hV=
    gaussianPhysicalFamilyIntegral η C W0 W1 (Finset.univ : Finset (∀i,slots i))
      (fun p=>compensationSubsetWeight η W Yp (fun i=>p i |>.val) J)
      (fun p=>⟮slotProduct (fun i=>p i |>.val) (Finset.univ\J)⟯)
      (fun p=>X/elementNorm (slotProduct (fun i=>p i |>.val) J))
      (fun p=>Y/elementNorm (slotProduct (fun i=>p i |>.val) J))
      (fun i : SelectedSlot J=>W i.val)
      (fun p i=>elementNorm (p i.val).val/Yp i.val) V hV U R := rfl

end

lemma lowCommonDyad_norm_of_bound (X Y U R B : ℝ) (degree : ℕ) (V : 𝒮ℂ)
    (hV : HasCompactSupport (V:ℝ→ℂ))
    (hb : ∀t : ℝ,‖∑p : ∀i,slots i,compensationSubsetWeight η W Yp (fun i=>p i |>.val) J*
      compensationRowTest η C W0 W1 (fun i=>p i |>.val) J X Y U t*
        selectedSlotFactor W Yp (fun i=>p i |>.val) J t‖≤B*(1+‖t‖)^degree) :
    ‖lowCommonDyad η C W0 W1 slots W Yp J X Y U R V hV‖≤
      B*gaussianJointMoment V hV degree (U/R) := by
  let f := fun t : ℝ=>(∑p : ∀i,slots i,compensationSubsetWeight η W Yp (fun i=>p i |>.val) J*
      compensationRowTest η C W0 W1 (fun i=>p i |>.val) J X Y U t*
        selectedSlotFactor W Yp (fun i=>p i |>.val) J t)*gaussianJointDensity V hV (U/R) t
  have hi := JointLogSeparation.weighted_schwartz_integrable (gaussianJointDensity V hV <| U/R) degree |>.const_mul B
  have hmajor (t : ℝ) : ‖f t‖≤B*((1+‖t‖)^degree*‖gaussianJointDensity V hV (U/R) t‖) := by
    dsimp only [f]
    rw [norm_mul]
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_right (hb t)
      <| norm_nonneg <| gaussianJointDensity V hV (U/R) t
  simpa only [f,lowCommonDyad,gaussianJointMoment,integral_const_mul] using (norm_integral_le_of_norm_le hi <| Filter.Eventually.of_forall hmajor)

end

theorem low_central_gaussian_dyad (η : HeckeFamily.Character) (S : EisIdeals)
    (hS : ∀P∈S,P.IsMaximal) (hbad : fixedBadPrimes⊆S)
    {K : ℕ} (ell : Fin K→ℝ) (hell : ∀i,0≤ell i) (hsum : ∑i,ell i≤1/6)
    (a b ε : ℝ) (ha : 0<a) (hε : 0<ε) (hε1 : ε<1)
    (W0 W1 : ℝ→ℂ) (a0 b0 a1 b1 M : ℝ) (ha0 : 0<a0) (ha1 : 0<a1)
    (hab1 : a1<b1) (hM : 0≤M)
    (hW0 : Function.support W0⊆Set.Icc a0 b0) (hW1 : Function.support W1⊆Set.Icc a1 b1)
    (hW0s : ContDiff ℝ ∞ W0) (hW1s : ContDiff ℝ ∞ W1) (hWM : ∀x,‖W1 x‖≤M) :
    ∃degree : ℕ,∃C : ℝ,0<C ∧ ∀ᶠZ : ℝ in Filter.atTop,1<Z ∧
    ∀(T : Fin K→Finset PrimeIdeal),(∀i P,P∈T i→Supported P.val)→
      (∀i P,P∈T i→P.val∉S)→Pairwise (fun i j=>Disjoint (T i) <| T j)→
      (∀i P,P∈T i→a*Z^ell i≤𝒩 P.val ∧ 𝒩 P.val≤b*Z^ell i)→
    ∀(J : Finset <| Fin K)(U : ℝ),0<U→
      Z^(1+lowSelectedLength ell J-ε/2)≤U→U≤Z^(1+lowSelectedLength ell J+ε/2)→
    ∀(W : Fin K→ℝ→ℂ),(∀i x,‖W i x‖≤1)→
    ∀(V : 𝒮ℂ)(hV : HasCompactSupport (V:ℝ→ℂ)),
      ‖lowCommonDyad η (calibrationForSet S hS) W0 W1 (fun i=>canonicalSlotSupport <| T i)
        W (fun i=>Z^ell i) J (Z ^ᵣ (17/48)) (Z ^ᵣ (23/48)) U
          (Z^(1+lowSelectedLength ell J)) V hV‖≤
        C*Z^(3/16+254*ε)*gaussianJointMoment V hV degree (U/Z^(1+lowSelectedLength ell J)) := by
  obtain ⟨degree,C,hC,he⟩ := low_central_compensated_tuple η S hS hbad ell hell hsum
    a b ε ha hε hε1 W0 W1 a0 b0 a1 b1 M ha0 ha1 hab1 hM hW0 hW1 hW0s hW1s hWM
  refine ⟨degree,C,hC,?_⟩
  filter_upwards [he] with Z hZ
  refine ⟨hZ.1,?_⟩
  intro T hT hout hdis hnorm J U hU hlo hhi W hW V hV
  apply lowCommonDyad_norm_of_bound
  intro t
  simpa only [mul_assoc,mul_left_comm,mul_comm] using hZ.2 T hT hout hdis hnorm J U hU hlo hhi W hW t

lemma slotProduct_subtype {K : ℕ} (p : Fin K→Eis) (J : Finset <| Fin K) :
    slotProduct p J=∏i : J,p i.val := by rw [Finset.prod_coe_sort];rfl

lemma eventually_low_physical_scales {K : ℕ} (ell : Fin K→ℝ) (hell : ∀i,0≤ell i)
    (hsum : ∑i,ell i≤1/6) (b : ℝ) :
    ∀ᶠZ : ℝ in Filter.atTop,1<Z ∧
      ∀(slots : Fin K→Finset Eis),(∀i x,x∈slots i→x≠0)→
      (∀i x,x∈slots i→elementNorm x≤b*Z^ell i)→
      ∀(J : Finset <| Fin K)(p : ∀i,slots i),
      1≤Z ^ᵣ (17/48)/elementNorm (slotProduct (fun i=>p i |>.val) J) ∧
      1≤Z ^ᵣ (23/48)/elementNorm (slotProduct (fun i=>p i |>.val) J) := by
  filter_upwards [Filter.eventually_gt_atTop (1:ℝ),
    (tendsto_rpow_atTop <| show 0<(3/16:ℝ) by norm_num).eventually
      (Filter.eventually_ge_atTop <| max 1 b^K)] with Z hZ hc
  refine ⟨hZ,?_⟩
  intro slots hn hnorm J p
  have hl :=
    slotProduct_norm_pos _ (fun i=>hn i _ (p i).property) J
  have hb := lowUnselectedProduct_norm_bound ell hell hsum (max 1 b) Z (le_max_left _ _) hZ.le
    slots (fun i n hm=>hnorm i n hm |>.trans <| mul_le_mul_of_nonneg_right (le_max_right _ _) <| by positivity)
    J fun i=>p i.val
  rw [←slotProduct_subtype (fun i=>p i |>.val) J] at hb
  have hLX : elementNorm (slotProduct (fun i=>p i |>.val) J)≤Z ^ᵣ (17/48) := by
    apply hb.trans
    exact le_of_le_of_eq (mul_le_mul_of_nonneg_right hc <| by positivity) <| by rw [←Real.rpow_add <| lt_trans zero_lt_one hZ];norm_num
  constructor
  · exact one_le_div hl |>.mpr hLX
  · exact one_le_div hl |>.mpr <| hLX.trans
      <| Real.rpow_le_rpow_of_exponent_le hZ.le <| by norm_num

lemma low_remote_power (Z ell ε : ℝ) (N : ℕ) (hZ : 1≤Z) (hell : ell≤1/6)
    (hN : 13/3≤ε/2*(N:ℝ)) :
    Z*(Z^(1+ell))^2/(Z^(ε/2))^N≤Z ^ᵣ (-1) := by
  have hz := lt_of_lt_of_le zero_lt_one hZ
  have hsq : (Z^(1+ell))^2=Z^(2*(1+ell)) := by
    rw [←Real.rpow_natCast,←Real.rpow_mul hz.le]
    congr 1
    push_cast
    ring
  rw [hsq,show (Z^(ε/2))^N=Z^(ε/2*(N:ℝ)) by rw [←Real.rpow_natCast,←Real.rpow_mul hz.le],show Z*Z^(2*(1+ell))=Z^(1+2*(1+ell)) by rw [Real.rpow_add hz,Real.rpow_one],←Real.rpow_sub hz]
  exact Real.rpow_le_rpow_of_exponent_le hZ <| by linarith

def lowRemote (Z ell ε T : ℝ) : Prop :=
  T/Z^(1+ell)≤(Z^(ε/2))⁻¹ ∨ Z^(ε/2)≤T/Z^(1+ell)

theorem low_remote_gaussian_dyads (S : EisIdeals) (hS : ∀P∈S,P.IsMaximal)
    {K : ℕ} (ell : Fin K→ℝ) (hell : ∀i,0≤ell i) (hsum : ∑i,ell i≤1/6)
    (b ε : ℝ) (hε : 0<ε) (V : 𝒮ℂ) (hV : HasCompactSupport (V:ℝ→ℂ))
    (W0 W1 : ℝ→ℂ) (a0 b0 a1 b1 B0 B1 : ℝ) (ha0 : 0<a0) (ha1 : 0<a1)
    (hB0 : 0≤B0) (hB1 : 0≤B1)
    (hW0 : Function.support W0⊆Set.Icc a0 b0) (hW1 : Function.support W1⊆Set.Icc a1 b1)
    (hWB0 : ∀x,‖W0 x‖≤B0) (hWB1 : ∀x,‖W1 x‖≤B1) :
    ∃C : ℝ,0<C ∧ ∀ᶠZ : ℝ in Filter.atTop,1<Z ∧
    ∀(η : HeckeFamily.Character)(T : Fin K→Finset PrimeIdeal),(∀i P,P∈T i→Supported P.val)→
      (∀i P,P∈T i→𝒩 P.val≤b*Z^ell i)→
    ∀(J : Finset <| Fin K)(W : Fin K→ℝ→ℂ),(∀i x,‖W i x‖≤1)→
      let f := fun j : ℕ=>if lowRemote Z (lowSelectedLength ell J) ε <| (2:ℝ)^j then
        ‖lowCommonDyad η (calibrationForSet S hS) W0 W1 (fun i=>canonicalSlotSupport <| T i)
          W (fun i=>Z^ell i) J (Z ^ᵣ (17/48)) (Z ^ᵣ (23/48)) ((2:ℝ)^j)
            (Z^(1+lowSelectedLength ell J)) V hV‖ else 0
      Summable f ∧ (∑'j : ℕ,f j)≤C*Z ^ᵣ (-1) := by
  have hep : 0<ε/2 := by linarith
  obtain ⟨N,hN⟩ := exists_nat_gt <| (13/3:ℝ)/(ε/2)
  have hN' : (13/3:ℝ)≤ε/2*(N:ℝ) := by
    have hh := div_lt_iff₀ hep |>.mp hN
    nlinarith
  obtain ⟨Cg,hCg,he⟩ := gaussianPhysicalFamily_remote_polynomial V hV N
    a0 b0 a1 b1 B0 B1 ha0 ha1 hB0 hB1
  let q := elementNorm (calibrationForSet S hS).generator
  let C0 := Cg*(q*(128*max 1 b)^K)
  have hq : 0<q := calibration_elementNorm_pos _
  refine ⟨C0,by positivity,?_⟩
  filter_upwards [eventually_low_physical_scales ell hell hsum b] with Z hZ
  refine ⟨hZ.1,?_⟩
  intro η T hT hnorm J W hW
  dsimp only [lowRemote]
  have hz := lt_trans zero_lt_one hZ.1
  have hslots := fun i=>canonicalSlotSupport_nonzero _ <| hT i
  have hs := hZ.2 _ hslots (by
    intro i n hn
    obtain ⟨P,hP,rfl⟩ := Finset.mem_image.mp hn
    rw [primaryTuple_norm P <| hT i P hP]
    exact hnorm i P hP) J
  have hh := he η S hS W0 W1
    (HasCompactSupport.of_support_subset_isCompact isCompact_Icc hW0)
    (HasCompactSupport.of_support_subset_isCompact isCompact_Icc hW1)
    hW0 hW1 hWB0 hWB1 (Finset.univ : Finset (∀i,canonicalSlotSupport <| T i))
    (fun p=>compensationSubsetWeight η W (fun i=>Z^ell i) (fun i=>p i |>.val) J)
    (fun p=>⟮slotProduct (fun i=>p i |>.val) (Finset.univ\J)⟯)
    (fun p=>Z ^ᵣ (17/48)/elementNorm (slotProduct (fun i=>p i |>.val) J))
    (fun p=>Z ^ᵣ (23/48)/elementNorm (slotProduct (fun i=>p i |>.val) J))
    (fun p _=>hs p |>.1) (fun p _=>hs p |>.2)
    (fun i : SelectedSlot J=>W i.val) (fun p i=>elementNorm (p i.val).val/Z^ell i.val)
    (Z^(1+lowSelectedLength ell J)) (Z^(ε/2)) (by positivity) <| Real.one_le_rpow hZ.1.le hep.le
  simp only [←lowCommonDyad_eq_family] at hh
  refine ⟨?_,?_⟩
  · convert hh.1 using 1
    funext j
    ring
  · have hhFinal := hh.2.trans <| show _≤C0*Z ^ᵣ (-1) from by
      have hm := compensation_scale_mass_bound η (calibrationForSet S hS) ell hell hsum b Z hZ.1.le T hT hnorm J W hW
      calc
        _≤Cg*(q*(128*max 1 b)^K*Z)*(Z^(1+lowSelectedLength ell J))^2/(Z^(ε/2))^N := by gcongr
        _ ≤ _ :=
          le_of_eq_of_le (by ring) <| mul_le_mul_of_nonneg_left (low_remote_power Z (lowSelectedLength ell J) ε N hZ.1.le
          (by have hb := lowLength_bounds ell hell hsum J;linarith) hN') <| by positivity
    convert hhFinal using 1
    apply tsum_congr
    intro j
    ring

lemma not_lowRemote_bounds (Z ell ε U : ℝ) (hZ : 0<Z)
    (h : ¬lowRemote Z ell ε U) :
    Z^(1+ell-ε/2)≤U ∧ U≤Z^(1+ell+ε/2) := by
  simp only [lowRemote,not_or,not_le] at h
  apply lowCentral_ratio_bounds Z U ell ε hZ
  · have he : Z^(-ε/2)=(Z^(ε/2))⁻¹ := by
      rw [show -ε/2=-(ε/2) by ring,Real.rpow_neg hZ.le]
    linarith
  · exact h.2.le

theorem low_central_gaussian_dyads (η : HeckeFamily.Character) (S : EisIdeals)
    (hS : ∀P∈S,P.IsMaximal) (hbad : fixedBadPrimes⊆S)
    {K : ℕ} (ell : Fin K→ℝ) (hell : ∀i,0≤ell i) (hsum : ∑i,ell i≤1/6)
    (a b ε : ℝ) (ha : 0<a) (hε : 0<ε) (hε1 : ε<1)
    (V : 𝒮ℂ) (hV : HasCompactSupport (V:ℝ→ℂ))
    (W0 W1 : ℝ→ℂ) (a0 b0 a1 b1 M : ℝ) (ha0 : 0<a0) (ha1 : 0<a1)
    (hab1 : a1<b1) (hM : 0≤M)
    (hW0 : Function.support W0⊆Set.Icc a0 b0) (hW1 : Function.support W1⊆Set.Icc a1 b1)
    (hW0s : ContDiff ℝ ∞ W0) (hW1s : ContDiff ℝ ∞ W1) (hWM : ∀x,‖W1 x‖≤M) :
    ∃C : ℝ,0<C ∧ ∀ᶠZ : ℝ in Filter.atTop,1<Z ∧
    ∀(T : Fin K→Finset PrimeIdeal),(∀i P,P∈T i→Supported P.val)→
      (∀i P,P∈T i→P.val∉S)→Pairwise (fun i j=>Disjoint (T i) <| T j)→
      (∀i P,P∈T i→a*Z^ell i≤𝒩 P.val ∧ 𝒩 P.val≤b*Z^ell i)→
    ∀(J : Finset <| Fin K)(W : Fin K→ℝ→ℂ),(∀i x,‖W i x‖≤1)→
      let f := fun j : ℕ=>if lowRemote Z (lowSelectedLength ell J) ε <| (2:ℝ)^j then 0 else
        ‖lowCommonDyad η (calibrationForSet S hS) W0 W1 (fun i=>canonicalSlotSupport <| T i)
          W (fun i=>Z^ell i) J (Z ^ᵣ (17/48)) (Z ^ᵣ (23/48)) ((2:ℝ)^j)
            (Z^(1+lowSelectedLength ell J)) V hV‖
      Summable f ∧ (∑'j : ℕ,f j)≤C*Z^(3/16+256*ε) := by
  obtain ⟨degree,C,hC,he⟩ := low_central_gaussian_dyad η S hS hbad ell hell hsum
    a b ε ha hε hε1 W0 W1 a0 b0 a1 b1 M ha0 ha1 hab1 hM hW0 hW1 hW0s hW1s hWM
  obtain ⟨Cm,hCm,hm⟩ := gaussianJointMoment_summed V hV degree ε hε
  refine ⟨C*Cm,mul_pos hC hCm,?_⟩
  filter_upwards [he] with Z hZ
  refine ⟨hZ.1,?_⟩
  intro T hT hout hdis hnorm J W hW
  let R := Z^(1+lowSelectedLength ell J)
  let f := fun j : ℕ=>if lowRemote Z (lowSelectedLength ell J) ε <| (2:ℝ)^j then 0 else
    ‖lowCommonDyad η (calibrationForSet S hS) W0 W1 (fun i=>canonicalSlotSupport <| T i)
      W (fun i=>Z^ell i) J (Z ^ᵣ (17/48)) (Z ^ᵣ (23/48)) ((2:ℝ)^j) R V hV‖
  have hz := lt_trans zero_lt_one hZ.1
  obtain ⟨hsm,hmb⟩ := hm R <| by positivity
  have hb (j : ℕ) : f j≤C*Z^(3/16+254*ε)*
      (((2:ℝ)^j)^ε*gaussianJointMoment V hV degree ((2:ℝ)^j/R)) := by
    dsimp only [f]
    split_ifs with hj
    · exact mul_nonneg (by positivity) <| mul_nonneg (by positivity) <| gaussianJointMoment_nonneg V hV degree _
    · obtain ⟨hlo,hhi⟩ := not_lowRemote_bounds Z (lowSelectedLength ell J) ε ((2:ℝ)^j) hz hj
      apply hZ.2 T hT hout hdis hnorm J ((2:ℝ)^j) (by positivity) hlo hhi W hW V hV |>.trans
      apply mul_le_mul_of_nonneg_left _ <| by positivity
      exact le_mul_of_one_le_left (gaussianJointMoment_nonneg V hV degree _) <| Real.one_le_rpow (one_le_pow₀ <| by norm_num) hε.le
  have hn (j : ℕ) : 0≤f j := by dsimp [f];split_ifs <;>positivity
  have hsumf := Summable.of_nonneg_of_le hn hb <| hsm.mul_left <| C*Z^(3/16+254*ε)
  refine ⟨hsumf,?_⟩
  calc
    _ ≤ C*Z^(3/16+254*ε)*(∑'j : ℕ,((2:ℝ)^j)^ε*gaussianJointMoment V hV degree ((2:ℝ)^j/R)) :=
      le_of_le_of_eq (hsumf.tsum_le_tsum hb <| hsm.mul_left _) tsum_mul_left
    _ ≤ _ :=
      le_trans (mul_le_mul_of_nonneg_left hmb <| by positivity) <| by
      dsimp only [R]
      rw [←Real.rpow_mul hz.le]
      calc
        _=C*Cm*(Z^(3/16+254*ε)*Z^((1+lowSelectedLength ell J)*ε)) := by ring
        _≤_ := by
          rw [←Real.rpow_add hz]
          apply mul_le_mul_of_nonneg_left _ (mul_pos hC hCm).le
          have hh := lowLength_bounds ell hell hsum J
          exact Real.rpow_le_rpow_of_exponent_le hZ.1.le <| by nlinarith

lemma low_dyad_norm_split (f : ℕ→ℂ) (p : ℕ→Prop) [DecidablePred p]
    (hc : Summable fun j=>if p j then 0 else ‖f j‖)
    (hr : Summable fun j=>if p j then ‖f j‖ else 0) :
    Summable f ∧ ‖∑'j,f j‖≤(∑'j,if p j then 0 else ‖f j‖)+(∑'j,if p j then ‖f j‖ else 0) := by
  have he (j : ℕ) : ‖f j‖=(if p j then 0 else ‖f j‖)+(if p j then ‖f j‖ else 0) := by
    split_ifs <;>ring
  have hn := hc.add hr |>.congr fun j=>he j |>.symm
  refine ⟨hn.of_norm,?_⟩
  apply norm_tsum_le_tsum_norm hn |>.trans_eq
  exact tsum_congr he |>.trans <| hc.tsum_add hr

theorem low_all_gaussian_dyads (η : HeckeFamily.Character) (S : EisIdeals)
    (hS : ∀P∈S,P.IsMaximal) (hbad : fixedBadPrimes⊆S)
    {K : ℕ} (ell : Fin K→ℝ) (hell : ∀i,0≤ell i) (hsum : ∑i,ell i≤1/6)
    (a b ε : ℝ) (ha : 0<a) (hε : 0<ε) (hε1 : ε<1)
    (V : 𝒮ℂ) (hV : HasCompactSupport (V:ℝ→ℂ))
    (W0 W1 : ℝ→ℂ) (a0 b0 a1 b1 B0 B1 : ℝ) (ha0 : 0<a0) (ha1 : 0<a1)
    (hab1 : a1<b1) (hB0 : 0≤B0) (hB1 : 0≤B1)
    (hW0 : Function.support W0⊆Set.Icc a0 b0) (hW1 : Function.support W1⊆Set.Icc a1 b1)
    (hW0s : ContDiff ℝ ∞ W0) (hW1s : ContDiff ℝ ∞ W1)
    (hWB0 : ∀x,‖W0 x‖≤B0) (hWB1 : ∀x,‖W1 x‖≤B1) :
    ∃C : ℝ,0<C ∧ ∀ᶠZ : ℝ in Filter.atTop,1<Z ∧
    ∀(T : Fin K→Finset PrimeIdeal),(∀i P,P∈T i→Supported P.val)→
      (∀i P,P∈T i→P.val∉S)→Pairwise (fun i j=>Disjoint (T i) <| T j)→
      (∀i P,P∈T i→a*Z^ell i≤𝒩 P.val ∧ 𝒩 P.val≤b*Z^ell i)→
    ∀(J : Finset <| Fin K)(W : Fin K→ℝ→ℂ),(∀i x,‖W i x‖≤1)→
      let f := fun j : ℕ=>lowCommonDyad η (calibrationForSet S hS) W0 W1 (fun i=>canonicalSlotSupport <| T i)
          W (fun i=>Z^ell i) J (Z ^ᵣ (17/48)) (Z ^ᵣ (23/48)) ((2:ℝ)^j)
            (Z^(1+lowSelectedLength ell J)) V hV
      Summable f ∧ ‖∑'j : ℕ,f j‖≤C*Z^(3/16+256*ε) := by
  obtain ⟨Cc,hCc,hcentral⟩ := low_central_gaussian_dyads η S hS hbad ell hell hsum
    a b ε ha hε hε1 V hV W0 W1 a0 b0 a1 b1 B1 ha0 ha1 hab1 hB1 hW0 hW1 hW0s hW1s hWB1
  obtain ⟨Cr,hCr,hremote⟩ := low_remote_gaussian_dyads S hS ell hell hsum b ε hε V hV
    W0 W1 a0 b0 a1 b1 B0 B1 ha0 ha1 hB0 hB1 hW0 hW1 hWB0 hWB1
  refine ⟨Cc+Cr,add_pos hCc hCr,?_⟩
  filter_upwards [hcentral,hremote] with Z hc hr
  refine ⟨hc.1,?_⟩
  intro T hT hout hdis hnorm J W hW
  have hc' := hc.2 T hT hout hdis hnorm J W hW
  have hr' := hr.2 η T hT (fun i P hP=>hnorm i P hP |>.2) J W hW
  dsimp only at hc' hr' ⊢
  have hh := low_dyad_norm_split _ (fun j=>lowRemote Z (lowSelectedLength ell J) ε <| (2:ℝ)^j) hc'.1 hr'.1
  refine ⟨hh.1,hh.2.trans ?_⟩
  have hp : Z ^ᵣ (-1)≤Z^(3/16+256*ε) := Real.rpow_le_rpow_of_exponent_le hc.1.le <| by linarith
  exact le_trans (add_le_add hc'.2 hr'.2) <| le_of_le_of_eq (add_le_add le_rfl <| mul_le_mul_of_nonneg_left hp hCr.le) <| by ring

end OAI.SevenEighths.ProbePhysical
