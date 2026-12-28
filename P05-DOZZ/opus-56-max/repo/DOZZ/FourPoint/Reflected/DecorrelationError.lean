module

public import DOZZ.FourPoint.Reflected.CopiedWilliamsLaw
public import DOZZ.Brownian.LateralTranslation
import Mathlib.Tactic
public import DOZZ.FourPoint.Reflected.OrderedCutSqueeze
public import DOZZ.Correlations.Tails.WilliamsPolarMassLaw
public import DOZZ.FourPoint.Reflected.IndependentRegroup
public import DOZZ.Statements.FourPoint.FourPointT
public import DOZZ.Statements.GMC.GmcRootedMeasure
public import DOZZ.Statements.Complex.RealUpperTail
public import DOZZ.Statements.GFFStructure.DiskGreenKernel
public import DOZZ.FourPoint.Reflected.SourceOuterMoments
import DOZZ.FourPoint.Reflected.Normalization
public import DOZZ.FourPoint.Reflected.SpatialBoundary
import DOZZ.FourPoint.Reflected.ReflectionCutRealMoments
public import DOZZ.Brownian.Lateral.CircleRegularization
public import DOZZ.Brownian.ReflectionExponentBounds
public import DOZZ.FourPoint.Reflected.FullSpatialComparison
public import DOZZ.FourPoint.TaylorKernelMass
public import DOZZ.FourPoint.Reflected.MassFiniteness
public import DOZZ.GMC.SharpMoments.LimitWeightedFatou
public import DOZZ.Statements.Complex.ComplexPolydisc
public import DOZZ.Statements.FourPoint.GammaHalfMoment
public import DOZZ.Statements.Correlations.ComplexifyNCharges
public import DOZZ.GMC.SharpMoments.ExteriorScale

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

namespace DOZZ.Proofs

variable {Ω ζ : Type*} [MeasurableSpace Ω] {X : Ω → Distr} {Xc : Ω → ℂ → ℝ → ℝ} {P : Measure Ω}
  [MeasurableSpace ζ] (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc)
  (hm : Measurable (fun p : Ω × (ℂ × ℝ) => Xc p.1 p.2.1 p.2.2))
  (hcont : ∀ᵐ ω ∂P, Continuous (fun p : ℂ × ℝ => Xc ω p.1 p.2)) {γ : ℝ} (hγ : 0 < γ) (hγ₂ : γ < 2)
  {D : Ω → BrownianPath} {M N : Ω → Measure ℂ} (hN : Measurable N) {Z : Ω → Measure ℝ}
  (hD : AEMeasurable D P) (hfin : ∀ ω K, IsCompact K → K ⊆ ({0} : Set ℂ)ᶜ → N ω K < ⊤) {Y : Ω → ζ}
  (hwhole : ∀ (f : ℂ → ℝ≥0∞), Measurable f → ∀ G : TwoSidedPath × ℝ≥0∞ → ℝ≥0∞, Measurable G → (∫⁻ ω, G (originRadialPath Xc ω, ∫⁻ x in ({0} : Set ℂ)ᶜ, f x ∂M ω) ∂P) = ∫⁻ ω, G (originRadialPath Xc ω.1, ∫⁻ x in ({0} : Set ℂ)ᶜ, f x*ENNReal.ofReal (reflected_global_reinsertionWeight γ (originRadialPath Xc ω.1) x) ∂N ω.2) ∂P.prod P)
  (ν : ℝ)
  (hNa : ∀ ρ : ℝ, 0 < ρ → IsAdmissibleGMCVersion P (originLateralChart ρ) originLateralPlaneDensity (originLateralCircleRegularization Xc ρ) γ (fun ω => (N ω).restrict (originLateralChart ρ)))
  (hY : AEMeasurable Y P) (α₃ : ℝ) {q : ℝ} (hq : 0 < q)

include hD hY

/-- A change of lateral version with identical measure law leaves the copied polar observable
and its entire outer-past mark unchanged. -/
theorem reflected_copied_polar_law_congr [IsProbabilityMeasure P] {Z' : Ω → Measure ℝ} (hZ : AEMeasurable Z P) (hZ' : AEMeasurable Z' P) (hfin : ∀ᵐ ω ∂P, ∀ a b , Z ω (Icc a b) < ⊤) (hfin' : ∀ᵐ ω ∂P, ∀ a b , Z' ω (Icc a b) < ⊤) (hlaw : P.map Z' = P.map Z) :
    (P.prod P).map (fun ω  => (Y ω.1, ∫⁻ t,
       if 0 < t then ENNReal.ofReal (Real.exp
        (γ*(D ω.1 (Real.toNNReal t)-ν*t))) else 0  ∂Z' ω.2)) =
    (P.prod P).map  fun ω  => (Y ω.1, ∫⁻ t,
       if 0 < t then ENNReal.ofReal (Real.exp
        (γ*(D ω.1 (Real.toNNReal t)-ν*t))) else 0  ∂Z ω.2)  := by
  let H (p : (ζ × BrownianPath) × Measure ℝ) := (p.1.1, reflectedInwardPolarMassCode γ ν (p.1.2,p.2))
  have hF  := reflected_measurable_inwardPolarMassCode γ ν
  have hH : Measurable H := (measurable_fst.comp measurable_fst).prodMk
    (by fun_prop)
  have hp (W : Ω → Measure ℝ) (hW : AEMeasurable W P)
      (hf : ∀ᵐ ω ∂P, ∀ a b : ℝ, W ω (Icc a b) < ⊤) :
      (P.prod P).map (fun ω  => (Y ω.1, ∫⁻ t,
         if 0 < t then ENNReal.ofReal (Real.exp
          (γ*(D ω.1 (Real.toNNReal t)-ν*t))) else 0  ∂W ω.2)) =
      ((P.map fun ω => (Y ω,D ω)).prod (P.map W)).map H := by
    have hpack : AEMeasurable (fun ω : Ω × Ω => ((_,_),W ω.2)) _ :=
      ((hY.prodMk hD).comp_quasiMeasurePreserving measurePreserving_fst.quasiMeasurePreserving).prodMk
        (hW.comp_quasiMeasurePreserving measurePreserving_snd.quasiMeasurePreserving)
    have he : (fun ω  => (Y ω.1, ∫⁻ t,
         if 0 < t then ENNReal.ofReal (Real.exp
          (γ*(D ω.1 (Real.toNNReal t)-ν*t))) else 0  ∂W ω.2)) =ᵐ[P.prod P]
        fun ω => H ((Y ω.1,D ω.1),W ω.2) := by
      filter_upwards [measurePreserving_snd.quasiMeasurePreserving.ae hf] with ω hω
      exact Prod.ext rfl (reflected_inwardPolarMassCode_eq γ ν hω).symm
    rw [Measure.map_congr he]
    change (P.prod P).map (H ∘ _) = _
    rw [← AEMeasurable.map_map_of_aemeasurable hH.aemeasurable hpack,
      reflected_map_prod_ae (hY.prodMk hD) hW]
  grind

/-- Deterministic translation of the independent inner lateral copy leaves the Williams law
and its correlated outer-past mark unchanged. -/
theorem reflected_copied_translated_williams_joint_law (hB : IsBrownianReal (fun t p => p t) (P.map D)) (hZ : IsLateralGMCOf P γ Z) (hDZ : IndepFun D Z P) (hYD : IndepFun Y D P) (hν : 0 < ν) {Qν : Measure BrownianPath} (hQν : IsNegativeConditionedBrownianLaw ν Qν) (T : ℝ≥0) :
    (P.prod P).map (fun ω  => (Y ω.1, ∫⁻ t,
      (if 0 < t then ENNReal.ofReal (Real.exp
        (γ * (D ω.1 (Real.toNNReal t) - ν * t))) else 0) ∂(Z ω.2).map (fun s => s - (T : ℝ)))) =
      (P.map Y).prod
        ((((((brownianMaximumReferenceLaw ν).prod Qν).map
          (fun v => (v.1, negativeConditionedLastExitSegment v.1 v.2))).prod Qν).prod
            (P.map Z)).map (williamsMassFunctional γ)) := by
  let _  := hZ.2.2.1
  let ZT ω := (Z ω).map fun s => s - (T : ℝ)
  have ht := lateralGMC_random_translation γ hZ hD hDZ (fun _ => -(T : ℝ)) measurable_const
  have hZT : AEMeasurable ZT P := ht.1
  exact (reflected_copied_polar_law_congr (γ := γ) hD ν hY hZ.2.2.2.1 hZT hZ.2.2.2.2.1 (by
      filter_upwards [hZ.2.2.2.2.1] with ω hω a b
      change (Z ω).map _ _ < ⊤
      rw [Measure.map_apply (show Measurable  fun s : ℝ => s - _  from measurable_id.sub_const _) measurableSet_Icc, show (fun s : ℝ => s - (T : ℝ)) ⁻¹' Icc a b = Icc (a+T) (b+T) by simp]
      grind) (by grind)).trans
      (by
      let _  := hZ.2.2.1
      let F := reflectedInwardPolarMassCode γ ν
      have hF  := reflected_measurable_inwardPolarMassCode γ ν
      have hpair  :=
        (hY.comp_quasiMeasurePreserving measurePreserving_fst.quasiMeasurePreserving).prodMk
          ((hD.comp_quasiMeasurePreserving measurePreserving_fst.quasiMeasurePreserving).prodMk
            ((hZ.2.2.2.1).comp_quasiMeasurePreserving measurePreserving_snd.quasiMeasurePreserving))
      have he : (fun ω  => (Y ω.1, ∫⁻ t,
           if 0 < t then ENNReal.ofReal (Real.exp (γ * (D ω.1 (Real.toNNReal t)-ν*t))) else 0 
            ∂Z ω.2)) =ᵐ[P.prod P]  fun ω  => (Y ω.1, F (D ω.1,Z ω.2))  := by
        filter_upwards [ measurePreserving_snd.quasiMeasurePreserving.ae hZ.2.2.2.2.1 ] with ω hω
        exact Prod.ext rfl (reflected_inwardPolarMassCode_eq γ ν hω).symm
      rw [Measure.map_congr he]
      have hm := AEMeasurable.map_map_of_aemeasurable
        (measurable_id.prodMap hF).aemeasurable hpair
      change ((P.prod P).map fun ω : _ => (Y ω.1,(D ω.1,Z ω.2))).map
        (Prod.map id F) = (P.prod P).map  fun ω : _ => (Y ω.1,F (D ω.1,Z ω.2))  at hm
      rw [← hm, reflected_copied_triple_law hY hD hZ.2.2.2.1 hYD,
        ← Measure.map_prod_map _ _ measurable_id hF,
        Measure.map_id, ← (indepFun_iff_map_prod_eq_prod_map_map hD hZ.2.2.2.1).mp hDZ, AEMeasurable.map_map_of_aemeasurable hF.aemeasurable (hD.prodMk hZ.2.2.2.1)]
      simp only [Function.comp_def]
      rw [Measure.map_congr (hZ.2.2.2.2.1.mono fun ω => reflected_inwardPolarMassCode_eq γ ν), williams_polar_mass_law γ hD hB hZ hDZ hν hQν])

omit hD hY

/-- Finite moments with two-sided multiplicative comparison differ by the comparison error.
Only the original moment needs a finiteness bound; the copied one inherits it. -/
theorem reflected_moment_comparison_error {a b : ℝ≥0∞} {m : ℝ} (hm : 1 ≤ m) (ha : a ≠ ⊤) (hab : a ≤ ENNReal.ofReal m*b) (hba : b ≤ ENNReal.ofReal m*a) :
    b ≠ ⊤ ∧ |a.toReal-b.toReal| ≤ (m-1)*m*a.toReal := by
  have hm0 : 0 ≤ m := zero_le_one.trans hm
  have hb : b ≠ ⊤ := ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ha) hba
  have hab' : a.toReal ≤ m*b.toReal := by
    have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hb) hab
    simp_all
  have hba' : b.toReal ≤ m*a.toReal := by
    have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ha) hba
    simp_all
  have hbound := mul_le_mul_of_nonneg_left hba' (sub_nonneg.mpr hm)
  refine ⟨hb, abs_sub_le_iff.mpr ⟨?_, ?_⟩⟩
  · linarith
  nlinarith

include hX hc hm hcont hγ hγ₂ hN hfin hwhole hNa hq in
/-- The actual source comparison retains a specified carrier and its complete radial/mass
observable law. These properties are all supplied by `reflected_copied_radial_plane_observable`.
In particular the carrier can be chosen before the insertion point or separation radii. -/
theorem reflected_source_full_lateral_comparison_on_carrier (hM : IsGMCOf P X γ M) (α₁ α₂ : ℝ) {z : ℂ} (hz : ‖z‖ ≤ 1) {U₀ U₁ : Set ℂ} (hU₀ : IsOpen U₀) (hU₁ : IsOpen U₁) (hroot₀ : U₀ ⊆ ({0, 1})ᶜ) (hroot₁ : U₁ ⊆ ({0, 1})ᶜ) {A : Set ℂ} (hA : MeasurableSet A) (hU₀A : U₀ ⊆ A) (hU₁A : U₁ ⊆ Aᶜ) {R r η : ℝ} (hR0 : 0 ≤ R) (hR : R ≤ 1/2) (hr : 0 < r) (hη : 0 < η) (hn₀ : ∀ x ∈ U₀, ‖x‖ ≤ R*r) (hn₁ : ∀ x ∈ U₁, r ≤ ‖x‖) (hD : Metric.closedBall 3 (1/8) ⊆ U₁) :
    let J := fun U p => ∫⁻ x in U,
        ENNReal.ofReal (gammaHalfKernel γ α₁ α₂ α₃ z x)*
          ENNReal.ofReal (reflected_global_reinsertionWeight γ p.1 x) ∂N p.2
    let original := ∫⁻ ω,
        ( ∫⁻ x in U₀, ENNReal.ofReal (gammaHalfKernel γ α₁ α₂ α₃ z x) ∂M ω +
          ∫⁻ x in U₁, ENNReal.ofReal (gammaHalfKernel γ α₁ α₂ α₃ z x) ∂M ω )^(-q) ∂P
    let copied := ∫⁻ p ,
        (J U₀ (p.1, p.2.1)+J U₁ (p.1, p.2.2))^(-q) ∂(P.map (originRadialPath Xc)).prod (P.prod P)
    let m := ENNReal.ofReal (Real.exp (γ^2*(2*R+η)/2*(q^2+q)))
    original ≤ m*copied ∧ copied ≤ m*original := by
  let _  := hX.1
  let Ar := originRadialPath Xc
  let Qr := P.map Ar
  let _ : IsProbabilityMeasure Qr := inferInstance
  have hb := reflected_full_spatial_comparison (P := P) (X := X) (Xc := Xc) (γ := γ) (α₁ := α₁) (α₂ := α₂) (α₃ := α₃) (z := z) (N := N) (Q := Qr) (U₀ := U₀) (U₁ := U₁) (A := A) (R := R) (r := r) (η := η) (q := q) hX hc hm hN hfin hNa hU₀ hU₁ hroot₀ hroot₁ hA hU₀A hU₁A hR0 hR hr hη hn₀ hn₁ hD hq (show  ∫⁻ a, ∫⁻ ω, (∫⁻ x in Metric.closedBall (3 : ℂ) (1/8), ENNReal.ofReal (gammaHalfKernel γ α₁ α₂ α₃ z x)* ENNReal.ofReal (reflected_global_reinsertionWeight γ a x) ∂N ω)^(-q) ∂P ∂P.map (originRadialPath Xc)  < ⊤ by
      let _  := hX.1
      let D := Metric.closedBall (3 : ℂ) (1/8)
      let k : ℂ → ℝ≥0∞ := fun x => ENNReal.ofReal (gammaHalfKernel γ α₁ α₂ α₃ z x)
      have hk  := (gammaHalfKernel_measurable γ z α₁ α₂ α₃).ennreal_ofReal
      have hD : MeasurableSet D := measurableSet_closedBall
      have hD0 : D ⊆ ({0})ᶜ := by
        intro x hx hx0
        subst x
        norm_num [D] at hx
      have he (μ : Measure ℂ) :  ∫⁻ x in ({0})ᶜ, D.indicator k x ∂μ  =
          ∫⁻ x in D, k x ∂μ := by
        rw [setLIntegral_indicator hD, inter_eq_left.mpr hD0]
      have hw (a : TwoSidedPath) (μ : Measure ℂ) :
           ∫⁻ x in ({0})ᶜ, D.indicator k x*
            ENNReal.ofReal (reflected_global_reinsertionWeight γ a x) ∂μ  =
          ∫⁻ x in D, k x*ENNReal.ofReal (reflected_global_reinsertionWeight γ a x) ∂μ := by
        rw [show (fun x => D.indicator k x*ENNReal.ofReal _) =
            D.indicator  fun x => k x*ENNReal.ofReal (reflected_global_reinsertionWeight γ a x)  by
            funext x
            by_cases hx : x ∈ D <;> simp [hx], setLIntegral_indicator hD, inter_eq_left.mpr hD0]
      have hL := hwhole (D.indicator k) (hk.indicator hD)
        _ (measurable_snd.pow_const (-q))
      have hI := reflected_global_mass_iterated (P := P) (N := N) (f := D.indicator k) γ (originRadialPath_aemeasurable (P := P) (X := X) (Xc := Xc) hc hcont) (-q) hN hfin (hk.indicator hD)
      simp only [he, hw] at hL hI
      rw [← hI, ← hL]
      let w  := (2 : ℝ)^(-∑ i : Fin 3, |γ* ![-γ/2, α₁, α₂]  i|)*
        (4 : ℝ)^(-|γ*α₃|)
      obtain ⟨C, _, hb⟩ := equatorGFF_GMC_ball_moment_bound (P := P) (X := X) (γ := γ) (M := M) (p := -q) (K := {(3 : ℂ)}) hX hγ hγ₂ hM (lt_of_le_of_lt (neg_nonpos.mpr hq.le) (by positivity)) isCompact_singleton
      have hpoint ω :
          (∫⁻ x in Metric.closedBall (3 : ℂ) (1/8),
            ENNReal.ofReal (gammaHalfKernel γ α₁ α₂ α₃ z x) ∂M ω)^(-q) ≤
          ENNReal.ofReal (w^(-q))*M ω (Metric.ball (3 : ℂ) (1/8))^(-q) := by
        have hl : ENNReal.ofReal ((2 : ℝ)^(-∑ i : Fin 3, |γ*(![-γ/2, α₁, α₂] : Fin 3 → ℝ) i|)* (4 : ℝ)^(-|γ*α₃|))*(M ω) (Metric.ball (3 : ℂ) (1/8)) ≤ ∫⁻ x in Metric.closedBall (3 : ℂ) (1/8), ENNReal.ofReal (gammaHalfKernel γ α₁ α₂ α₃ z x) ∂ M ω  := by
            let D := Metric.closedBall (3 : ℂ) (1/8)
            have hn y (hy : ‖y‖ ≤ 1) : y ∉ D := by
              intro hd
              have hh := norm_sub_norm_le (3 : ℂ) y
              rw [show ‖(3 : ℂ)‖ = 3 by norm_num, norm_sub_rev] at hh
              grind [Metric.mem_closedBall, dist_eq_norm]
            have ha y (hy : ‖y‖ ≤ 1) : ((M ω).restrict D) {y} = 0 := by
              simp_all
            have hl := coulombMass_fixed_disk_lower γ ((M ω).restrict D) α₃ ![-γ/2, α₁, α₂] ![z, 0, 1] (by
                intro i
                fin_cases i
                · assumption
                · simp
                simp)
            rw [Measure.restrict_apply measurableSet_ball,
              inter_eq_left.mpr Metric.ball_subset_closedBall, ← gammaHalfMass_eq_coulombMass γ α₁ α₂ α₃ z (ha z hz) (ha 0 (by simp)) (ha 1 (by simp))] at hl
            assumption
        have hanti : (∫⁻ x in Metric.closedBall (3 : ℂ) (1/8),
            ENNReal.ofReal (gammaHalfKernel γ α₁ α₂ α₃ z x) ∂M ω)^(-q) ≤
            (ENNReal.ofReal w*M ω (Metric.ball (3 : ℂ) (1/8)))^(-q) := by
          rw [ENNReal.rpow_neg, ENNReal.rpow_neg]
          gcongr
        rwa [ENNReal.mul_rpow_of_ne_top ENNReal.ofReal_ne_top (by
            let _ := hM.1 ω
            simp),
          ENNReal.ofReal_rpow_of_pos (by positivity)] at hanti
      apply lt_of_le_of_lt (lintegral_mono hpoint)
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact lt_of_le_of_lt (mul_le_mul' le_rfl (hb 3 (Set.mem_singleton _) _ (by norm_num) (by norm_num)).2)
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)).ne
  let k : ℂ → ℝ≥0∞ := fun x => ENNReal.ofReal (gammaHalfKernel γ α₁ α₂ α₃ z x)
  have hk : Measurable k := (gammaHalfKernel_measurable γ z α₁ α₂ α₃).ennreal_ofReal
  let U := U₀ ∪ U₁
  have hU : MeasurableSet U := hU₀.measurableSet.union hU₁.measurableSet
  have hU0 : U ⊆ ({0} : Set ℂ)ᶜ := by
    grind
  have hdis : Disjoint U₀ U₁ := Set.disjoint_left.mpr fun x hx₀ hx₁ =>
    hU₁A hx₁ (hU₀A hx₀)
  have hsource (μ : Measure ℂ) :  ∫⁻ x in ({0} : Set ℂ)ᶜ, U.indicator k x ∂μ  =
       ∫⁻ x in U₀, k x ∂μ + ∫⁻ x in U₁, k x ∂μ  := by
    rw [setLIntegral_indicator hU, inter_eq_left.mpr hU0]
    exact lintegral_union hU₁.measurableSet hdis
  let W : TwoSidedPath × ℂ → ℝ≥0∞ := fun p =>
    ENNReal.ofReal (reflected_global_reinsertionWeight γ p.1 p.2)
  have hcopied (a : TwoSidedPath) (μ : Measure ℂ) :
       ∫⁻ x in ({0} : Set ℂ)ᶜ, U.indicator k x*W (a, x) ∂μ  =
       ∫⁻ x in U₀, k x*W (a, x) ∂μ + ∫⁻ x in U₁, k x*W (a, x) ∂μ  := by
    rw [show (fun x => U.indicator k x*W _) = U.indicator  fun x => k x*W (a, x)  by
        funext x
        by_cases hx : x ∈ U <;> simp [hx], setLIntegral_indicator hU, inter_eq_left.mpr hU0]
    exact lintegral_union hU₁.measurableSet hdis
  have hlaw := hwhole _ (hk.indicator hU)
    _ (measurable_snd.pow_const (-q))
  have hit := reflected_global_mass_iterated (P := P) (A := Ar) (N := N) γ (originRadialPath_aemeasurable (P := P) (X := X) (Xc := Xc) hc hcont) (-q) hN hfin (hk.indicator hU)
  dsimp only [W] at hcopied
  simp only [hsource, hcopied] at hlaw hit
  have hprod := lintegral_prod
    _
    (show Measurable  fun p : TwoSidedPath × Ω =>
      ( ∫⁻ x in U₀, k x*W (p.1, x) ∂N p.2 + ∫⁻ x in U₁, k x*W (p.1, x) ∂N p.2 )^(-q)  by simpa only [W, hcopied] using (reflected_chart_parameter_mass_measurable (N := N) (F := fun p => U.indicator k p.2*W p) (by simp) hN hfin (((hk.indicator hU).comp measurable_snd).mul (reflected_global_reinsertionWeight_measurable γ).ennreal_ofReal)).pow_const _).aemeasurable (μ := Qr) (ν := P)
  grind

/-- Inverse moment of the sum of the literal inner and exterior source masses. -/
def reflected_source_separatedMoment {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (M : Ω → Measure ℂ) (γ α₁ α₂ α₃ : ℝ) (z : ℂ) (s r q : ℝ) : ℝ≥0∞ :=
  ∫⁻ ω, ((∫⁻ x in reflected_innerRegion s,
    ENNReal.ofReal (gammaHalfKernel γ α₁ α₂ α₃ z x) ∂M ω)+
    (∫⁻ x in reflected_outerRegion r,
    ENNReal.ofReal (gammaHalfKernel γ α₁ α₂ α₃ z x) ∂M ω))^(-q) ∂P

/-- The same moment with two independent lateral copies and one common radial path. -/
def reflected_copied_separatedMoment {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (Xc : Ω → ℂ → ℝ → ℝ) (N : Ω → Measure ℂ)
    (γ α₁ α₂ α₃ : ℝ) (z : ℂ) (s r q : ℝ) : ℝ≥0∞ :=
  let J := fun (U : Set ℂ) (p : TwoSidedPath × Ω) => ∫⁻ x in U,
    ENNReal.ofReal (gammaHalfKernel γ α₁ α₂ α₃ z x)*
      ENNReal.ofReal (reflected_global_reinsertionWeight γ p.1 x) ∂N p.2
  ∫⁻ p : TwoSidedPath × (Ω × Ω),
    (J (reflected_innerRegion s) (p.1,p.2.1)+
     J (reflected_outerRegion r) (p.1,p.2.2))^(-q)
    ∂(P.map (originRadialPath Xc)).prod (P.prod P)

include hX hc hm hcont hγ hγ₂ hN hfin hwhole hNa hq

/-- A specified actual source carrier gives a uniform finite error bound. No copied moment
bound is assumed: the copied moment's finiteness follows from the source comparison. -/
theorem reflected_source_separated_moment_error (hM : IsGMCOf P X γ M) (α₁ α₂ : ℝ) :
    ∃ C , 0 < C ∧ ∀ z (ξ s : ℝ),
      ‖z‖ ≤ 1 → ‖z‖ < ‖z‖^(1-ξ) →
      0 < ‖z‖^(1-ξ) → ‖z‖^(1-ξ) ≤ 1 →
      0 < s → s/‖z‖^(1-ξ) ≤ 1/2 →
      let original := reflected_source_separatedMoment P M γ α₁ α₂ α₃ z s (‖z‖^(1-ξ)) q
      let copied := reflected_copied_separatedMoment P Xc N γ α₁ α₂ α₃ z s (‖z‖^(1-ξ)) q
      let m := Real.exp (γ^2*(3*(s/‖z‖^(1-ξ)))/2*(q^2+q))
      original ≠ ⊤ ∧ copied ≠ ⊤ ∧
        |original.toReal-copied.toReal| ≤ (m-1)*m*C := by
  obtain ⟨C,hC,hCbound⟩ := reflected_outerMass_inverse_moment_uniform     hX hγ hγ₂ hM q hq.le α₁ α₂ α₃
  refine ⟨C,hC,?_⟩
  intro z ξ s hz hzsep hr hr1 hs hsep
  let r := ‖z‖^(1-ξ)
  obtain ⟨hU₀,hU₁,hroot₀,hroot₁,hpart₀,hpart₁,hn₀,hn₁,hD⟩ :=
    reflected_separated_region_geometry  s hs hr hr1 hsep
  have hb := reflected_source_full_lateral_comparison_on_carrier        (R := s/r) (r := r) (η := s/r) (q := q) hX hc hm hcont hγ hγ₂ hN hfin hwhole hNa α₃ hq hM α₁ α₂ hz hU₀ hU₁ hroot₀ hroot₁ Metric.isOpen_ball.measurableSet hpart₀ hpart₁ (by positivity) hsep hr (by positivity) hn₀ hn₁ hD
  simp only [show 2*(s/r)+s/r = 3*(s/r) by ring] at hb
  let original := reflected_source_separatedMoment P M γ α₁ α₂ α₃ z s r q
  let copied := reflected_copied_separatedMoment P Xc N γ α₁ α₂ α₃ z s r q
  let m := Real.exp (γ^2*(3*(s/r))/2*(q^2+q))
  change original ≤ ENNReal.ofReal m*copied ∧ copied ≤ ENNReal.ofReal m*original at hb
  have ho : original ≤ _ := LE.le.trans (by
                                             apply lintegral_mono_ae
                                             filter_upwards [reflected_source_outerMass_eq_comparison_region (P := P) (X := X) (γ := γ) (M := M) (ξ := ξ) (z := z) hX hγ hγ₂ hM α₁ α₂ α₃ hzsep] with ω hω
                                             rw [hω]
                                             exact ennreal_rpow_antitone_of_nonpos (le_add_left le_rfl) (neg_nonpos.mpr hq.le)) (hCbound z ξ hz hr1)
  have hoFin : original ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top ho
  have hm1 : 1 ≤ m := Real.one_le_exp (by
    positivity)
  obtain ⟨hcFin,herr⟩ := reflected_moment_comparison_error (a := original) (b := copied) (m := m) hm1 hoFin hb.1 hb.2
  have hoReal : original.toReal ≤ C := by
    grind [ENNReal.toReal_ofReal, ENNReal.toReal_mono, ENNReal.ofReal_ne_top]
  refine ⟨hoFin,hcFin,herr.trans ?_⟩
  gcongr

end DOZZ.Proofs
