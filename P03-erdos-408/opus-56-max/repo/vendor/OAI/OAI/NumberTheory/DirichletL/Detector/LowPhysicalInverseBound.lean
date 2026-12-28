module

public import OAI.NumberTheory.DirichletL.Detector.LowNominalEnergy
public import OAI.NumberTheory.DirichletL.Detector.LowInverseNormalize

public section

namespace OAI

open scoped Classical

namespace SevenEighths.ProbePhysical

open CanonicalQuadraticSieve RayFourExpansion

local notation "O" => ActualEisensteinCubic.O

local notation "Id" => Ideal O

theorem low_physical_inverse_normalized (η) (S : Finset Id)
    (hS : ∀P∈S,P.IsMaximal) (hbad : fixedBadPrimes⊆S)
    {K } (ell) (hell : ∀i,0≤ell i) (hsum : ∑i,ell i≤1/6)
    (a b aCut bCut ε) (ha : 0<a) (haCut : 0<aCut) (hbCut : 0<bCut)
    (hε : 0<ε) (hε1 : ε≤1) :
    ∃degree : ℕ,∃C : ℝ,0<C ∧ ∀ᶠZ : ℝ in Filter.atTop,1<Z ∧
    ∀(T : Fin K→Finset PrimeIdeal),(∀i P,P∈T i→Supported P.val)→
      (∀i P,P∈T i→P.val∉S)→Pairwise (fun i j=>Disjoint (T i) (T j))→
      (∀i P,P∈T i→a*Z^ ell i ≤ Ideal.absNorm P.val ∧ Ideal.absNorm P.val ≤b*Z^ ell i)→
    ∀(J : Finset (Fin K))(p : LowUnselectedTuple (fun i=>canonicalSlotSupport (T i)) J),
    ∀X : ℝ,0<X→Z^(1+lowSelectedLength ell J-ε/2)≤X→X≤Z^(1+lowSelectedLength ell J+ε/2)→
    ∀(W : Fin K→ℝ→ℂ),(∀i x,‖W i x‖≤1)→∀t : ℝ,
      let L := elementNorm (∏i : J,(p i).val)
      let Q := lowPhysicalScale (calibrationForSet S hS) (Z^(17/48:ℝ)/L) (Z^(23/48:ℝ)/L)
      ∀(hX0 : 0<Z^(17/48)/L)(hY0 : 0<Z^(23/48)/L),
      (Real.sqrt Q)⁻¹/(2*Real.pi)*
        lowInverseMass (calibrationForSet S hS) aCut bCut haCut hbCut
          (Z^(17/48:ℝ)/L) (Z^(23/48:ℝ)/L) hX0 hY0
          (lowSelectedInverseRow Finset.univ
            (lowSelectedWeight η (fun i=>canonicalSlotSupport (T i)) J W (fun i=>Z^ ell i) t)
            η S hS (lowSelectedIdeal (fun i=>canonicalSlotSupport (T i)) J) X t)≤
        C*(1+‖t‖)^degree*Z^(507*ε/2) := by
  let q := elementNorm (calibrationForSet S hS).generator
  let c := min 1 a ^K
  let B := max 1 b ^K
  have hq : 0<q := calibration_elementNorm_pos _
  have hc : 0<c := by positivity
  have hB : 0<B := by positivity
  let Ck := 2*bCut*(q/c^2)
  have hCk : 0<Ck := by positivity
  obtain ⟨degree,C,ZC,hbound⟩ := show ∃degree : ℕ,∃C : ℝ,0<C ∧ ∀ᶠZ : ℝ in Filter.atTop,1<Z ∧ ∀(T : Fin K→Finset PrimeIdeal),(∀i P,P∈T i→Supported P.val)→ (∀i P,P∈T i→P.val∉S)→Pairwise (fun i j=>Disjoint (T i) (T j))→ (∀i P,P∈T i→(Ideal.absNorm P.val:ℝ)≤b*Z^ ell i)→ ∀(J : Finset (Fin K))(R : Finset O), (∀z∈R,z≠0 ∧ elementNorm z≤Ck*Z^(5/6-2*lowUnselectedLength ell J))→ ∀X : ℝ,0<X→Z^(1+lowSelectedLength ell J-ε/2)≤X→X≤Z^(1+lowSelectedLength ell J+ε/2)→ ∀(W : Fin K→ℝ→ℂ),(∀i x,‖W i x‖≤1)→∀(Y : Fin K→ℝ)(t : ℝ)(σ : RayRing), ∑z∈R,‖lowSelectedInverseRow Finset.univ (lowSelectedWeight η (fun i=>canonicalSlotSupport (T i)) J W Y t) η S hS (lowSelectedIdeal (fun i=>canonicalSlotSupport (T i)) J) X t σ z‖^2 ≤ C*(1+‖t‖)^degree*Z^(5/6-2*lowUnselectedLength ell J +507*ε) by
      obtain ⟨degree,C,Z₀,hC,hZ₀,he⟩ := low_selected_physical_energy η S hS hbad K Ck ε hCk hε hε1
      refine ⟨degree,C,hC,?_⟩
      filter_upwards [show ∀ᶠZ : ℝ in Filter.atTop,1<Z ∧ ∀J : Finset (Fin K), ∏i : SelectedSlot J,max 1 (b*Z^ ell i.val) ≤Z^(lowSelectedLength ell J+ε/2) by
          filter_upwards [Filter.eventually_gt_atTop 1,
            (tendsto_rpow_atTop (show 0<ε/2 by linarith)).eventually (Filter.eventually_ge_atTop (max 1 b ^K))] with Z hZ hc
          refine ⟨hZ,?_⟩
          intro J
          apply (show ∏i : SelectedSlot J,max 1 (b*Z^ ell i.val) ≤ max 1 b ^K*Z^ lowSelectedLength ell J by
              have hZ := hZ.le
              calc
                _≤∏i : SelectedSlot J,max 1 b*Z^ ell i.val := by
                  apply Finset.prod_le_prod₀ (fun _ _=>le_trans zero_le_one (le_max_left _ _))
                  intro i hi
                  apply max_le
                  · exact one_le_mul_of_one_le_of_one_le (le_max_left _ _) (Real.one_le_rpow hZ (hell i.val))
                  · exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
                _= max 1 b ^ Fintype.card (SelectedSlot J) *Z^ lowSelectedLength ell J := by
                  rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,
                    ←Real.rpow_sum_of_pos (lt_of_lt_of_le zero_lt_one hZ)]
                  rfl
                _≤_ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (le_max_left _ _) (by simpa  using Finset.card_le_card (Finset.subset_univ (Finset.univ\J)))) (by positivity)).trans
          calc
            _≤Z^(ε/2)*Z^ lowSelectedLength ell J := mul_le_mul_of_nonneg_right hc (by positivity)
            _=_ := by rw [←Real.rpow_add (lt_trans zero_lt_one hZ)];ring,Filter.eventually_ge_atTop Z₀] with Z hc hZ
      refine ⟨hc.1,?_⟩
      intro T hT hout hdis hnorm J R hR X hX hXlo hXhi W hW Y t σ
      obtain ⟨hd,hd1,hs,hscap⟩ := lowLength_bounds ell hell hsum J
      have hscale := lowCentralShift_scale Z X (lowSelectedLength ell J+ε/2) hc.1 hX
      rw [←hscale]
      apply he Z (lowUnselectedLength ell J) (lowSelectedLength ell J+ε/2)
        (lowCentralShift Z X (lowSelectedLength ell J+ε/2)) hZ hd hd1 (by linarith) (by linarith)
        (by
            have hZ := hc.1
            have hε := hε.le
            have he := lowCentralShift_scale Z X (lowSelectedLength ell J +ε/2) hZ hX
            rw [←he,Real.rpow_le_rpow_left_iff hZ] at hXlo hXhi
            grind)
        R hR T hT hout hdis J (fun i=>max 1 (b*Z^ ell i.val))
        (fun i=>le_max_left _ _)
        (fun i P hP=>(hnorm i.val P hP).trans (le_max_right _ _)) (hc.2 J) W hW Y t σ
  let C0 := (Fintype.card RayRing +1)*Real.sqrt (C*B^2/q)/(2*Real.pi)
  have hC0 : 0<C0 := by positivity
  refine ⟨degree,C0,hC0,?_⟩
  filter_upwards [hbound] with Z hZ
  refine ⟨hZ.1,?_⟩
  intro T hT hout hdis hnorm J p X hX hXlo hXhi W hW t
  dsimp only
  let L := elementNorm (∏i : J,(p i).val)
  let Q := lowPhysicalScale (calibrationForSet S hS) (Z^(17/48:ℝ)/L) (Z^(23/48:ℝ)/L)
  intro hX0 hY0
  have hz : 0<Z := lt_trans zero_lt_one hZ.1
  have hL : 0<L := lowUnselectedProduct_norm_pos _
    (fun i n hn=>canonicalSlotSupport_nonzero _ (hT i) n hn) J p
  have hnormE (i : Fin K) (n : O) (hn : n∈canonicalSlotSupport (T i)) :
      a*Z^ ell i ≤elementNorm n ∧ elementNorm n≤b*Z^ ell i := by
    obtain ⟨P,hP,rfl⟩ := Finset.mem_image.mp hn
    rw [primaryTuple_norm P (hT i P hP)]
    exact hnorm i P hP
  have hLlo : c*Z^ lowUnselectedLength ell J ≤L :=
    show min 1 a ^K*Z^ lowUnselectedLength ell J ≤elementNorm (∏i : J,(p i).val) by
        rw [elementNorm_finset_prod]
        calc
          _≤a^J.card*Z^ lowUnselectedLength ell J := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            exact (pow_le_pow_of_le_one (le_of_lt (lt_min zero_lt_one ha)) (min_le_left _ _) (by simpa using Finset.card_le_card (Finset.subset_univ J))).trans
              (pow_le_pow_left₀ (by positivity) (min_le_right _ _) _)
          _=_ := by
            rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_coe,
              ←Real.rpow_sum_of_pos hz,Finset.sum_coe_sort]
            rfl
          _≤_ := Finset.prod_le_prod₀ (fun _ _=>by positivity) (fun i _=>(fun i n hn=>(hnormE i n hn).1) i.val _ (p i).property)
  have hLhi : L≤B*Z^ lowUnselectedLength ell J :=
    show elementNorm (∏i : J,(p i).val)≤ max 1 b ^K*Z^ lowUnselectedLength ell J by
        rw [elementNorm_finset_prod]
        calc
          _≤_ := Finset.prod_le_prod₀
            (fun _ _=>by unfold elementNorm;positivity)
            (fun i _=>((fun i n hn=>(hnormE i n hn).2) i.val _ (p i).property).trans
              (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)))
          _=_ := by
            rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_coe,
              ←Real.rpow_sum_of_pos hz,Finset.sum_coe_sort]
            rfl
          _≤_ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (le_max_left _ _) (by simpa using Finset.card_le_card (Finset.subset_univ J))) (by positivity)
  have hQ : 0<Q := lowPhysicalScale_pos _ _ _ hX0 hY0
  let R := lowNumeratorRows aCut bCut haCut hbCut Q hQ
  let row := lowSelectedInverseRow Finset.univ
    (lowSelectedWeight η (fun i=>canonicalSlotSupport (T i)) J W (fun i=>Z^ ell i) t)
    η S hS (lowSelectedIdeal (fun i=>canonicalSlotSupport (T i)) J) X t
  have he (σ : RayRing) : ∑z∈R,‖row σ z‖^2 ≤
      C*(1+‖t‖)^degree*Z^(5/6-2*lowUnselectedLength ell J+507*ε) :=
    hZ.2 T hT hout hdis (fun i P hP=>(hnorm i P hP).2) J R (by
        intro z hzR
        refine ⟨by
            intro he
            have hh := (lowNumeratorRows_mem aCut bCut haCut hbCut Q hQ z).mp hzR
            rw [he,elementNorm,Ideal.span_singleton_zero,Ideal.absNorm_bot,Nat.cast_zero,zero_div] at hh
            exact hh (lowOuterCutoff_small aCut bCut haCut 0 (by positivity)),?_⟩
        apply ((div_le_iff₀ hQ).mp ((lowOuterCutoff_support aCut bCut haCut hbCut ((lowNumeratorRows_mem aCut bCut haCut hbCut Q hQ z).mp hzR)).2)).trans
        simpa only [Ck,mul_assoc] using mul_le_mul_of_nonneg_left
              (show lowPhysicalScale (calibrationForSet S hS) (Z^(17/48:ℝ)/L) (Z^(23/48:ℝ)/L)≤ elementNorm (calibrationForSet S hS).generator/c^2 *Z^(5/6-2* lowUnselectedLength ell J :ℝ) by
                  rw [lowPhysicalScale_source (calibrationForSet S hS) Z L hz]
                  calc
                    _≤_ :=
                      div_le_div_of_nonneg_left (by unfold elementNorm;positivity) (by positivity)
                        (pow_le_pow_left₀ (by positivity) hLlo 2)
                    _=_ := by
                      rw [mul_pow,show (Z^ lowUnselectedLength ell J)^2=Z^(2* lowUnselectedLength ell J) by
                          rw [←Real.rpow_natCast,←Real.rpow_mul hz.le]
                          ring,Real.rpow_sub hz]
                      ring)
              (show 0≤2*bCut by positivity)) X hX hXlo hXhi W hW (fun i=>Z^ ell i) t σ
  have hn (σ : RayRing) : Real.sqrt (∑z∈R,‖row σ z‖^2)/Real.sqrt Q≤
      Real.sqrt (C*B^2/q)*(1+‖t‖)^degree*Z^(507*ε/2) := by
    dsimp only [Q]
    rw [lowPhysicalScale_source _ Z L hz]
    rw [←Real.sqrt_div (Finset.sum_nonneg (fun _ _=>sq_nonneg _))]
    apply (Real.sqrt_le_sqrt (by
        calc
          _≤ C*(1+‖t‖)^degree*Z^(5/6-2* lowUnselectedLength ell J + 507*ε) /(q*Z^(5/6:ℝ)/L^2) :=
            div_le_div_of_nonneg_right (he σ) (by positivity)
          _= C*(1+‖t‖)^degree*Z^(5/6-2* lowUnselectedLength ell J + 507*ε) *L^2/(q*Z^(5/6:ℝ)) := by field_simp
          _≤ C*(1+‖t‖)^degree*Z^(5/6-2* lowUnselectedLength ell J + 507*ε) *(B*Z^ lowUnselectedLength ell J)^2/(q*Z^(5/6:ℝ)) := by
            gcongr
          _= C*B^2/q *(1+‖t‖)^degree*(Z^(5/6-2* lowUnselectedLength ell J + 507*ε)*(Z^ lowUnselectedLength ell J)^2/Z^(5/6:ℝ)) := by ring
          _=_ := by rw [show Z^(5/6-2* lowUnselectedLength ell J + 507*ε)*(Z^ lowUnselectedLength ell J)^2/Z^(5/6:ℝ)=Z^(507*ε) by
              rw [show (Z^ lowUnselectedLength ell J)^2=Z^(2* lowUnselectedLength ell J) by
                  rw [←Real.rpow_natCast,←Real.rpow_mul hz.le]
                  ring,←Real.rpow_add hz,←Real.rpow_sub hz]
              congr 1
              ring])).trans
    rw [Real.sqrt_mul (by positivity),Real.sqrt_mul (by positivity), show Real.sqrt (Z^(507*ε))=Z^(507*ε /2) by
        rw [Real.sqrt_eq_rpow,←Real.rpow_mul hz.le]
        congr 1
        ring]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_self_iff.mpr (Or.inr (one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg t))))) (by positivity)) (by positivity)
  change (Real.sqrt Q)⁻¹/(2*Real.pi)* ∑σ : RayRing,Real.sqrt (∑z∈R,‖row σ z‖^2) ≤_
  calc
    _=(∑σ : RayRing,Real.sqrt (∑z∈R,‖row σ z‖^2)/Real.sqrt Q)/(2*Real.pi) := by
      rw [←Finset.sum_div]
      ring
    _≤_ :=
      div_le_div_of_nonneg_right (Finset.sum_le_sum (fun σ _=>hn σ)) (by positivity)
    _≤_ := by
      simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
      dsimp [C0]
      calc
        _= Fintype.card RayRing *Real.sqrt (C*B^2/q)/(2*Real.pi) *(1+|t|)^degree*Z^(507*ε/2) := by ring
        _≤_ := by gcongr ; linarith
