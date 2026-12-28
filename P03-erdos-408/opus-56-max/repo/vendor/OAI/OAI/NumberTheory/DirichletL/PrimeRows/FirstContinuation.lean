module

public import OAI.NumberTheory.DirichletL.PrimeRows.Continuation
public import OAI.NumberTheory.DirichletL.PrimeRows.FirstAnalytic
public import OAI.NumberTheory.DirichletL.Detector.HighRowsFirstRamified

public section

namespace OAI.SevenEighths.ProbeHighRowFamily

open HeckeFamily HeckeInverseAmplification ProbePhysical ProbeEuler ProbeRow CanonicalQuadraticSieve CanonicalRowCompletion CompletedGauss

local notation "O" => HeckeFamily.O

theorem ramifiedCorrection_first_analytic_x (η : Character) (u : FreeRow) (P : PrimeIdeal)
    (hs : Supported P.val) (hQ : (4 : ℝ)≤P.val.absNorm) (w z : ℂ) (hz : (1/3 : ℝ)≤z.re) :
    AnalyticOnNhd ℂ (fun x =>ramifiedCorrection η u P hs x w z) {x : ℂ | 1/2<x.re} := by
  let : (Ideal.span {primaryGenerator P.val}:Ideal O).IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible (supported_primeGenerator_prime P hs).irreducible
  unfold ramifiedCorrection
  apply ramifiedClosed_first_analytic_x
  · simpa only [span_primaryGenerator_of_supported P.val hs] using hQ
  · exact actualACube_norm_le η _
  · exact hz

theorem ramifiedCorrection_first_analytic_w (η : Character) (u : FreeRow) (P : PrimeIdeal)
    (hs : Supported P.val) (hQ : (4 : ℝ)≤P.val.absNorm) (x z : ℂ)
    (hx : (1/2 : ℝ)≤x.re) (hz : (1/3 : ℝ)≤z.re) :
    Differentiable ℂ (fun w =>ramifiedCorrection η u P hs x w z) := by
  let : (Ideal.span {primaryGenerator P.val}:Ideal O).IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible (supported_primeGenerator_prime P hs).irreducible
  unfold ramifiedCorrection
  apply ramifiedClosed_first_analytic_w
  · simpa only [span_primaryGenerator_of_supported P.val hs] using hQ
  · exact actualACube_norm_le η _
  · exact hx
  · exact hz

theorem ramifiedCorrection_first_analytic_z (η : Character) (u : FreeRow) (P : PrimeIdeal)
    (hs : Supported P.val) (hQ : (4 : ℝ)≤P.val.absNorm) (x w : ℂ) (hx : (1/2 : ℝ)≤x.re) :
    AnalyticOnNhd ℂ (fun z =>ramifiedCorrection η u P hs x w z) {z : ℂ | 1/3<z.re} := by
  let : (Ideal.span {primaryGenerator P.val}:Ideal O).IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible (supported_primeGenerator_prime P hs).irreducible
  unfold ramifiedCorrection
  apply ramifiedClosed_first_analytic_z
  · simpa only [span_primaryGenerator_of_supported P.val hs] using hQ
  · exact actualACube_norm_le η _
  · exact hx

theorem ramifiedCorrection_first_bound (η : Character) (u : FreeRow) (P : PrimeIdeal)
    (hs : Supported P.val) (hQ : (4 : ℝ)≤P.val.absNorm) (x w z : ℂ)
    (hx : (51/100 : ℝ)≤x.re) (hw : -(1/100 : ℝ)≤w.re) (hz : (17/50 : ℝ)≤z.re) (hxw : 1≤x.re+w.re) :
    ‖ramifiedCorrection η u P hs x w z‖≤193 := by
  let p := primaryGenerator P.val
  have hp := supported_primeGenerator_prime P hs
  have hspan := span_primaryGenerator_of_supported P.val hs
  let : (Ideal.span {p}).IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible hp.irreducible
  have hg := supported_prime_data p hp (hspan.symm ▸ hs)
  exact ramifiedClosed_first_region_bound p hp hg.1 hg.2 _ _ _ x w z
    (hspan.symm ▸ hQ) (targetMonoid_norm_le_one η p) (by
        have h := actualAPhase_norm_le_one η p
        rw [←actualACube_sq,norm_pow] at h
        nlinarith)
    (actualSextic_unit_six p (unitPart u p hp) hg.1 hg.2 (unitPart_coprime u p hp)) hx hw hz hxw _ (multiplicity_lt_six u p hp)

theorem continuedCorrection_first_subpower (ε : ℝ) (hε : 0<ε) :
    ∃ C : ℝ,0<C ∧ ∀ (eps : ℝ) (S : Finset (Ideal O)) (hS : SourceExclusions S)
      (_hfirst : FirstTail eps S) (η : Character) (u : FreeRow) (x w z : ℂ),
      51/100 ≤x.re → -(1/100)≤w.re → 17/50 ≤z.re →
      1+eps≤x.re+w.re →
      ‖continuedCorrection S hS η u x w z‖≤C* (Ideal.span {u.val}:Ideal O).absNorm ^ε := by
  obtain ⟨C,hC,hbound⟩ := show ∃ C : ℝ,0<C ∧ ∀ (S : Finset (Ideal O)) (hS : SourceExclusions S) (η : Character) (u : FreeRow) (x w z : ℂ), (51/100 : ℝ)≤x.re → -(1/100 : ℝ)≤w.re → (17/50 : ℝ)≤z.re → 1≤x.re+w.re → ‖∏ P∈(ramifiedPrimes S u).attach, ramifiedCorrection η u P.val (outside_prime_supported S hS.bad P.val (Finset.mem_filter.mp P.property).2) x w z‖≤ C*((Ideal.span {u.val}:Ideal O).absNorm : ℝ)^ε by
      obtain ⟨C,hC,hbound⟩ := HeckeDeletionBounds.constant_pow_primeSupport_bound 193 ε (by norm_num) hε
      refine ⟨C,hC,?_⟩
      intro S hS η u x w z hx hw hz hxw
      rw [norm_prod]
      calc
        _ ≤ _ := by
          apply Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
          intro P hP
          exact ramifiedCorrection_first_bound η u P.val _
            (by exact_mod_cast hS.tail.norm_four P.val (Finset.mem_filter.mp P.property).2) x w z hx hw hz hxw
        _ = (193 : ℝ)^(ramifiedPrimes S u).card := by simp
        _ ≤ _ := by
          apply pow_le_pow_right₀ (by norm_num)
          rw [←HeckeDeletionBounds.primeSet_card]
          exact Finset.card_filter_le _ _
        _ ≤ _ := hbound _ (Ideal.span_singleton_eq_bot.not.mpr u.property.1)
  refine ⟨C*(3/2),by positivity,?_⟩
  intro eps S hS hfirst η u x w z hx hw hz hxw
  have hU := show ‖unramifiedProduct S η u x w z-1‖≤1/2 from product_defect_le _ _ hfirst.summable
      (fun P => unramifiedFactor_first_defect η u P.val (hfirst.norm_four P.val P.property)
        x w z eps hfirst.positive hx hz hw hxw) hfirst.half hfirst.small
  rw [continuedCorrection,norm_mul]
  apply (mul_le_mul (hbound S hS η u x w z hx hw hz (by linarith [hfirst.positive])) (show ‖unramifiedProduct S η u x w z‖≤3/2 by
      have hh := norm_add_le (unramifiedProduct S η u x w z-1) 1
      simp only [sub_add_cancel,norm_one] at hh
      linarith) (norm_nonneg _) (by positivity)).trans
  grind
