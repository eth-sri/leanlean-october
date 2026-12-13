module

public import OAI.NumberTheory.DirichletL.PrimeRows.FirstProduct
public import OAI.NumberTheory.DirichletL.Detector.HighRowsFirstHolomorphic
public import OAI.NumberTheory.DirichletL.Detector.HighRowsSelectedRamified
public import OAI.NumberTheory.DirichletL.Detector.HighRowsFirstNeighborhood
public import OAI.NumberTheory.DirichletL.PrimeRows.Agreement
public import OAI.NumberTheory.DirichletL.PrimeRows.FiniteNormalization

@[expose] public noncomputable section

namespace OAI.SevenEighths.ProbeHighRowFamily
open scoped Classical
open HeckeFamily HeckeInverseAmplification ProbePhysical ProbeEuler ProbeRow
open CanonicalQuadraticSieve CanonicalRowCompletion CompletedGauss

section
variable (η : Character) (u : FreeRow) (P : PrimeIdeal) (hs : Supported P.val)
  (hQ : (4 : ℝ)≤P.val.absNorm)
include hQ

theorem ramifiedCorrection_first_analytic_x (w z : ℂ) (hz : (1/3 : ℝ)≤z.re) :
    AnalyticOnNhd ℂ (ramifiedCorrection η u P hs · w z) {x : ℂ | 1/2<x.re} := by
  let :=
    PrincipalIdealRing.isMaximal_of_irreducible (supported_primeGenerator_prime P hs).irreducible
  unfold ramifiedCorrection
  apply ramifiedClosed_first_analytic_x
  · simpa only [span_primaryGenerator_of_supported P.val hs] using hQ
  · exact actualACube_norm_le η _
  · exact hz

theorem ramifiedCorrection_first_analytic_w (x z : ℂ)
    (hx : (1/2 : ℝ)≤x.re) (hz : (1/3 : ℝ)≤z.re) :
    Differentiable ℂ (ramifiedCorrection η u P hs x · z) := by
  let :=
    PrincipalIdealRing.isMaximal_of_irreducible (supported_primeGenerator_prime P hs).irreducible
  unfold ramifiedCorrection
  apply ramifiedClosed_first_analytic_w
  · simpa only [span_primaryGenerator_of_supported P.val hs] using hQ
  · exact actualACube_norm_le η _
  · exact hx
  · exact hz

theorem ramifiedCorrection_first_analytic_z (x w : ℂ) (hx : (1/2 : ℝ)≤x.re) :
    AnalyticOnNhd ℂ (ramifiedCorrection η u P hs x w) {z : ℂ | 1/3<z.re} := by
  let :=
    PrincipalIdealRing.isMaximal_of_irreducible (supported_primeGenerator_prime P hs).irreducible
  unfold ramifiedCorrection
  apply ramifiedClosed_first_analytic_z
  · simpa only [span_primaryGenerator_of_supported P.val hs] using hQ
  · exact actualACube_norm_le η _
  · exact hx

theorem ramifiedCorrection_first_bound (x w z : ℂ)
    (hx : (51/100 : ℝ)≤x.re) (hw : -(1/100 : ℝ)≤w.re) (hz : (17/50 : ℝ)≤z.re) (hxw : 1≤x.re+w.re) :
    ‖ramifiedCorrection η u P hs x w z‖≤193 := by
  let p := primaryGenerator P.val
  have hp := supported_primeGenerator_prime P hs
  have hspan := span_primaryGenerator_of_supported P.val hs
  let := PrincipalIdealRing.isMaximal_of_irreducible hp.irreducible
  have hg := supported_prime_data p hp <| hspan.symm ▸ hs
  have ha : ‖actualACube η p‖≤1 := by
    have h := actualAPhase_norm_le_one η p
    rw [←actualACube_sq,norm_pow] at h
    nlinarith [norm_nonneg (actualACube η p)]
  exact ramifiedClosed_first_region_bound p hp hg.1 hg.2 _ _ _ x w z
    (hspan.symm ▸ hQ) (targetMonoid_norm_le_one η p) ha
    (actualSextic_unit_six p (unitPart u p hp) hg.1 hg.2 <| unitPart_coprime u p hp) hx hw hz hxw _ <| multiplicity_lt_six u p hp

end

section
variable (ε : ℝ) (hε : 0<ε)
include hε

theorem ramified_product_first_subpower :
    ∃ C : ℝ,0<C ∧ ∀ (S : HeckeIdeals) (hS : SourceExclusions S)
      (η : Character) (u : FreeRow) (x w z : ℂ),
      (51/100 : ℝ)≤x.re → -(1/100 : ℝ)≤w.re → (17/50 : ℝ)≤z.re → 1≤x.re+w.re →
      ‖∏ P∈ramifiedPrimes S u |>.attach,
        ramifiedCorrection η u P.val
          (outside_prime_supported S hS.bad P.val (Finset.mem_filter.mp P.property).2) x w z‖≤
        C*𝒩 (⟮u.val⟯:HeckeIdeal)^ε := by
  obtain ⟨C,hC,hbound⟩ := HeckeDeletionBounds.constant_pow_primeSupport_bound 193 ε (by norm_num) hε
  refine ⟨C,hC,?_⟩
  intro S hS η u x w z hx hw hz hxw
  rw [norm_prod]
  calc
    _ ≤ ∏ P∈ramifiedPrimes S u |>.attach,(193 : ℝ) := by
      apply Finset.prod_le_prod₀ fun _ _ => norm_nonneg _
      intro P hP
      exact ramifiedCorrection_first_bound η u P.val _
        (by exact_mod_cast hS.tail.norm_four P.val (Finset.mem_filter.mp P.property).2) x w z hx hw hz hxw
    _ = (193 : ℝ)^(ramifiedPrimes S u).card := by simp
    _ ≤ _ :=
      le_trans (by
      apply pow_le_pow_right₀ <| by norm_num
      rw [←HeckeDeletionBounds.primeSet_card]
      exact Finset.card_filter_le _ _) <| hbound _ <| Ideal.span_singleton_eq_bot.not.mpr u.property.1

theorem continuedCorrection_first_subpower :
    ∃ C : ℝ,0<C ∧ ∀ (eps : ℝ) (S : HeckeIdeals) (hS : SourceExclusions S)
      (_hfirst : FirstTail eps S) (η : Character) (u : FreeRow) (x w z : ℂ),
      (51/100:ℝ)≤x.re → -(1/100:ℝ)≤w.re → (17/50:ℝ)≤z.re →
      1+eps≤x.re+w.re →
      ‖continuedCorrection S hS η u x w z‖≤C*𝒩 (⟮u.val⟯:HeckeIdeal)^ε := by
  obtain ⟨C,hC,hbound⟩ := ramified_product_first_subpower ε hε
  refine ⟨C*(3/2),by positivity,?_⟩
  intro eps S hS hfirst η u x w z hx hw hz hxw
  have hR := hbound S hS η u x w z hx hw hz <| by linarith [hfirst.positive]
  have hU := unramifiedProduct_first_defect eps S hfirst η u x w z hx hz hw hxw
  have hnorm : ‖unramifiedProduct S η u x w z‖≤3/2 := by
    have hh := norm_add_le (unramifiedProduct S η u x w z-1) (1:ℂ)
    simp only [sub_add_cancel,norm_one] at hh
    linarith
  rw [continuedCorrection,norm_mul]
  apply mul_le_mul hR hnorm (norm_nonneg _) (by positivity) |>.trans
  exact le_of_eq <| by ring

end

theorem unramifiedFactor_first_neighborhood_defect (η : Character) (u : FreeRow) (P : PrimeIdeal)
    (hP : 4≤P.val.absNorm) (x w z : ℂ) (eps : ℝ) (heps : 0<eps)
    (hx : (101/200:ℝ)≤x.re) (hz : (27/80:ℝ)≤z.re)
    (hw : -(3/200:ℝ)≤w.re) (hxw : 1+eps≤x.re+w.re) :
    ‖unramifiedFactor η u P x w z-1‖≤firstPrimeDefectBound eps P := by
  unfold unramifiedFactor
  split_ifs
  · simpa using firstPrimeDefectBound_nonneg eps P
  · apply unramifiedClosed_first_neighborhood_bound
    · exact_mod_cast hP
    · exact actualAPhase_norm_le_one η _
    · exact idealCoeff_norm_le_one η _
    · exact idealRowHom_norm u.val _
    · exact heps
    · exact hx
    · exact hz
    · exact hw
    · exact hxw

section
variable (eps : ℝ)

section
variable (S : HeckeIdeals) (hS : FirstTail eps S) (η : Character) (u : FreeRow)
include hS

theorem unramifiedProduct_first_neighborhood_analytic_x (w z : ℂ)
    (hw : -(3/200:ℝ)≤w.re) (hz : (27/80:ℝ)≤z.re) :
    AnalyticOnNhd ℂ (unramifiedProduct S η u · w z)
      {x : ℂ | max (101/200:ℝ) (1+eps-w.re)<x.re} := by
  apply normalProduct_analytic _ _ _ (Complex.isOpen_re_gt _) hS.summable
  · intro P
    by_cases h : P.val.val∣⟮u.val⟯
    · simpa only [unramifiedFactor,ite_eq_left h] using
        (analyticOnNhd_const : AnalyticOnNhd ℂ (fun _ : ℂ=>(1:ℂ)) _)
    · simp only [unramifiedFactor,ite_eq_right h]
      apply unramifiedClosed_first_analytic_x _ _ _ _ _ _
        (by exact_mod_cast hS.norm_four P.val P.property) (actualAPhase_norm_le_one η _)
        (idealCoeff_norm_le_one η _) (idealRowHom_norm u.val _) (by linarith) |>.mono
      intro x hx
      have hx' := lt_of_le_of_lt (le_max_left (101/200:ℝ) <| 1+eps-w.re) hx
      change (1/2:ℝ)<x.re
      linarith
  · intro P x hx
    have hx' := lt_of_le_of_lt (le_max_left (101/200:ℝ) <| 1+eps-w.re) hx
    have hxw := lt_of_le_of_lt (le_max_right (101/200:ℝ) <| 1+eps-w.re) hx
    exact unramifiedFactor_first_neighborhood_defect η u P.val (hS.norm_four P.val P.property)
      x w z eps hS.positive hx'.le hz hw <| by linarith
  · exact hS.half

theorem unramifiedProduct_first_neighborhood_analytic_w (x z : ℂ)
    (hx : (101/200:ℝ)≤x.re) (hz : (27/80:ℝ)≤z.re) :
    AnalyticOnNhd ℂ (unramifiedProduct S η u x · z)
      {w : ℂ | max (-(3/200:ℝ)) (1+eps-x.re)<w.re} := by
  apply normalProduct_analytic _ _ _ (Complex.isOpen_re_gt _) hS.summable
  · intro P
    by_cases h : P.val.val∣⟮u.val⟯
    · simpa only [unramifiedFactor,ite_eq_left h] using
        (analyticOnNhd_const : AnalyticOnNhd ℂ (fun _ : ℂ=>(1:ℂ)) _)
    · simp only [unramifiedFactor,ite_eq_right h]
      exact unramifiedClosed_first_analytic_w _ _ _ _ _ _
        (by exact_mod_cast hS.norm_four P.val P.property) (actualAPhase_norm_le_one η _)
        (idealCoeff_norm_le_one η _) (idealRowHom_norm u.val _) (by linarith) (by linarith) |>.mono
          <| Set.subset_univ _
  · intro P w hw
    have hw' := lt_of_le_of_lt (le_max_left (-(3/200:ℝ)) <| 1+eps-x.re) hw
    have hxw := lt_of_le_of_lt (le_max_right (-(3/200:ℝ)) <| 1+eps-x.re) hw
    exact unramifiedFactor_first_neighborhood_defect η u P.val (hS.norm_four P.val P.property)
      x w z eps hS.positive hx hz hw'.le <| by linarith
  · exact hS.half

theorem unramifiedProduct_first_neighborhood_analytic_z (x w : ℂ)
    (hx : (101/200:ℝ)≤x.re) (hw : -(3/200:ℝ)≤w.re) (hxw : 1+eps≤x.re+w.re) :
    AnalyticOnNhd ℂ (unramifiedProduct S η u x w) {z : ℂ | (27/80:ℝ)<z.re} := by
  apply normalProduct_analytic _ _ _ (Complex.isOpen_re_gt _) hS.summable
  · intro P
    change AnalyticOnNhd ℂ (if P.val.val∣⟮u.val⟯ then 1
      else idealUnramifiedCorrection η u P.val x w ·) _
    by_cases h : P.val.val∣⟮u.val⟯
    · simpa only [ite_eq_left h] using
        (analyticOnNhd_const : AnalyticOnNhd ℂ (fun _ : ℂ=>(1:ℂ)) _)
    · simp only [ite_eq_right h]
      apply unramifiedClosed_first_analytic_z _ _ _ _ _ _
        (by exact_mod_cast hS.norm_four P.val P.property) (actualAPhase_norm_le_one η _)
        (idealCoeff_norm_le_one η _) (idealRowHom_norm u.val _) (by linarith) |>.mono
      intro z hz
      grind
  · intro P z hz
    exact unramifiedFactor_first_neighborhood_defect η u P.val (hS.norm_four P.val P.property)
      x w z eps hS.positive hx hz.le hw hxw
  · exact hS.half

end

variable (heps : 0<eps) (S : HeckeIdeals) (hS : SourceExclusions S)
  (hfirst : FirstTail (eps/2) S) (η : Character) (u : FreeRow) (x w z : ℂ) (hx : (51/100:ℝ)≤x.re)
  (hw : -(1/100:ℝ)≤w.re) (hz : (17/50:ℝ)≤z.re) (hxw : 1+eps≤x.re+w.re)
include heps hfirst hx hw hz hxw

theorem continuedCorrection_first_boundary_x :
    AnalyticAt ℂ (continuedCorrection S hS η u · w z) x := by
  apply AnalyticAt.mul _ <| (unramifiedProduct_first_neighborhood_analytic_x (eps/2) S hfirst
    η u w z (by linarith) <| by linarith) x <| by grind
  apply Finset.analyticAt_fun_prod
  intro P hP
  exact (ramifiedCorrection_first_analytic_x η u P.val _
    (by exact_mod_cast hS.tail.norm_four P.val (Finset.mem_filter.mp P.property).2)
    w z <| by linarith) x <| by grind

theorem continuedCorrection_first_boundary_w :
    AnalyticAt ℂ (continuedCorrection S hS η u x · z) w := by
  apply AnalyticAt.mul _ <| (unramifiedProduct_first_neighborhood_analytic_w (eps/2) S hfirst
    η u x z (by linarith) <| by linarith) w <| by grind
  apply Finset.analyticAt_fun_prod
  intro P hP
  exact ((ramifiedCorrection_first_analytic_w η u P.val _
    (by exact_mod_cast hS.tail.norm_four P.val (Finset.mem_filter.mp P.property).2)
    x z (by linarith) (by linarith)).differentiableOn.analyticOnNhd
      (isOpen_univ : IsOpen (Set.univ : Set ℂ))) w <| Set.mem_univ w

theorem continuedCorrection_first_boundary_z :
    AnalyticAt ℂ (continuedCorrection S hS η u x w) z := by
  apply AnalyticAt.mul _ <| (unramifiedProduct_first_neighborhood_analytic_z (eps/2) S hfirst
    η u x w (by linarith) (by linarith) <| by linarith) z <| by grind
  apply Finset.analyticAt_fun_prod
  intro P hP
  exact (ramifiedCorrection_first_analytic_z η u P.val _
    (by exact_mod_cast hS.tail.norm_four P.val (Finset.mem_filter.mp P.property).2)
    x w <| by linarith) z <| by grind

end

theorem correctionTail_mono {S T : HeckeIdeals} (hS : CorrectionTail S) (hst : S⊆T) :
    CorrectionTail T := by
  let inc : {P : PrimeIdeal // P.val∉T}→{P : PrimeIdeal // P.val∉S} :=
    fun P=>⟨P.val,fun h=>P.property <| hst h⟩
  have hi : Function.Injective inc := fun P Q h => Subtype.ext <| congrArg (fun R : {P : PrimeIdeal // P.val∉S}=>R.val) h
  constructor
  · intro P hP
    exact hS.norm_four P fun h=>hP <| hst h
  · apply le_trans _ hS.small
    exact Summable.tsum_le_tsum_of_inj inc hi (fun P _=>globalPrimeDefectBound_nonneg P.val)
      (fun _=>le_rfl) (globalPrimeDefectBound_summable.subtype _) hS.summable

theorem firstTail_mono {eps : ℝ} {S T : HeckeIdeals} (hS : FirstTail eps S) (hst : S⊆T) :
    FirstTail eps T := by
  let inc : {P : PrimeIdeal // P.val∉T}→{P : PrimeIdeal // P.val∉S} :=
    fun P=>⟨P.val,fun h=>P.property <| hst h⟩
  have hi : Function.Injective inc := fun P Q h => Subtype.ext <| congrArg (fun R : {P : PrimeIdeal // P.val∉S}=>R.val) h
  refine ⟨hS.positive,?_,?_⟩
  · intro P hP
    exact hS.norm_four P fun h=>hP <| hst h
  · apply le_trans _ hS.small
    exact Summable.tsum_le_tsum_of_inj inc hi (fun P _=>firstPrimeDefectBound_nonneg eps P.val)
      (fun _=>le_rfl) (firstPrimeDefectBound_summable eps hS.positive |>.subtype _) hS.summable

theorem markedSourceExclusions (S : HeckeIdeals) (hS : SourceExclusions S) (T : Finset PrimeIdeal) :
    SourceExclusions <| markExclusions S T := {
  prime := markExclusions_prime S hS.prime T
  bad := hS.bad.trans Finset.subset_union_left
  tail := correctionTail_mono hS.tail Finset.subset_union_left }

theorem marked_firstTail (eps : ℝ) (S : HeckeIdeals) (hS : FirstTail eps S) (T : Finset PrimeIdeal) :
    FirstTail eps <| markExclusions S T := firstTail_mono hS Finset.subset_union_left

end OAI.SevenEighths.ProbeHighRowFamily
