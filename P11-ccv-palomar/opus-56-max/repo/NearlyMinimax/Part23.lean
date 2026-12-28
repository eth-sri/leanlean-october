module

public import Mathlib
public import NearlyMinimax.PaperGoals
public import NearlyMinimax.Part11
public import NearlyMinimax.Part12
public import NearlyMinimax.Part14
public import NearlyMinimax.Part17
public import NearlyMinimax.Part18
public import NearlyMinimax.Part19
public import NearlyMinimax.Part20
public import NearlyMinimax.Part22

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology RealInnerProductSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

namespace NearlyMinimax
section
attribute [local instance] Classical.propDecidable
def sourceRowSignedMeasure (d k D M q : ℕ) (a b C lam ℓ N μ) :
    (i : SourceRowIndex d D M q a b C lam ℓ N μ) →
      SignedMeasure (SourceRowMark d D M q a b C lam ℓ N μ i)
  | .inl .unit => highPacketSignedMeasure (Measure.dirac ()) a b D 2 D q C
      fun _ => finePairUnitMatrix d D
  | .inl .coarse => highPacketSignedMeasure (finePairTimeFieldMeasure d 0 ℓ) a b D 2 D q C
      (finePairTimeMatrix d (finePairDistanceMatrix d D))
  | .inl .fine => finePairPacketSignedMeasure (finePairTimeFieldMeasure d ℓ N) a b M q C
      (finePairTimeMatrix d (finePairDistanceMatrix d D))
  | .inr (.inl _) => highPacketSignedMeasure (Measure.dirac ()) a b D 1 D q C
      fun _ => finePairUnitMatrix d D
  | .inr (.inr i) => higherBandSignedRow d _
      _ D q a b C lam ℓ
      (higherBandFamilyUpper d ℓ N μ i.val) i.val.2

/-- The entire canonical source generator is an actual finite sum of
its constructed signed packet integrals, with numerical source guards. -/
theorem completeSourceUnion_signed_action {d k D M q : ℕ} [NeZero d]
    (C) (hD : 3 ≤ D) (hq : 1 ≤ q)
    (hM : highCenterResolutionThreshold C ≤ M)
    (Cfr lam ℓ N μ) (hCfr : 1 ≤ Cfr) (hℓ : 0 < ℓ) (hℓN : ℓ < N)
    (F) (hF : Measurable F)
    (L) (hFbound : ∀ e, ‖F e‖ ≤ L) :
    let R := completeSourceRows C k D M q Cfr lam ℓ N μ
    ∫ e, highUnionActivation R (highCenterMix C) e*F e ∂highUnionLaw R (highCenterMix C) =
      ∑ i, ∫ᵛ e, F (Sum.inl ⟨i,e⟩)
        ∂<•sourceRowSignedMeasure d k D M q _
          _ Cfr lam ℓ N μ i := by
  dsimp
  let a := C.densityLower+1/M
  let b := C.densityUpper-1/M
  have ha := high_source_interval_numeric C _ hM
  have hpos := sourceRowMass_positive_actual d k D M q hD hq a b ha.1 ha.2 Cfr
    (by linarith) lam ℓ N μ hℓ hℓN
  rw [highUnionSource_bounded_action C (completeSourceRows C k D M q Cfr lam ℓ N μ) (completeSourceRows_guards C k D M q hD hq hM Cfr lam ℓ N μ hCfr hℓ hℓN) hpos F hF L hFbound]
  congr! with i
  have sourceRow_activated_signed_action (F) (hF : Measurable F) (hFbound : ∀ e, ‖F e‖ ≤ L) : ∫ e, (sourceRowData d k D M q a b Cfr lam ℓ N μ).rowActivation i e * F e
    ∂(sourceRowData d k D M q a b Cfr lam ℓ N μ).rowLaw i =
    ∫ᵛ e, F e ∂<•sourceRowSignedMeasure d k D M q a b Cfr lam ℓ N μ i := by
    cases i with
    | inl p =>
      cases p
      · exact absoluteMarkLaw_signed_action _
          _
          (by fun_prop)
          (by fun_prop)
          (hpos (.inl .unit)) F hF L hFbound
      · exact absoluteMarkLaw_signed_action _
          _
          (highPacketMarkWeight_integrable _ a b D 2 D q Cfr _ (finePairTimeMatrix_measurable d _)
            (finePairTimeMatrix_cost_integrable d 0 ℓ _))
          (highPacketMarkWeight_measurable a b D 2 D q Cfr _ (finePairTimeMatrix_measurable d _))
          (hpos (.inl .coarse)) F hF L hFbound
      · exact absoluteMarkLaw_signed_action _
          _
          (finePairPacketWeight_integrable _ a b M q Cfr _ (finePairTimeMatrix_measurable d _)
            (finePairTimeMatrix_cost_integrable d ℓ N _))
          (finePairPacketWeight_measurable a b M q Cfr _ (finePairTimeMatrix_measurable d _))
          (hpos (.inl .fine)) F hF L hFbound
    | inr i =>
      cases i with
      | inl _ =>
        exact absoluteMarkLaw_signed_action _
          _
          (by fun_prop)
          (by fun_prop)
          (hpos (.inr (.inl ()))) F hF L hFbound
      | inr i =>
        let r := higherBandFamilyTarget i.val
        let m := higherBandFamilyGuardDegree M i.val
        let T := higherBandFamilyUpper d ℓ N μ i.val
        letI := higherBandCarrierMeasure_finite d r ℓ T i.property.1 i.val.2
        exact absoluteMarkLaw_signed_action _
          _
          (highPacketMarkWeight_integrable _ a b m r D q Cfr _
            (higherBandCarrierAmplitude_measurable d r D lam i.val.2)
            (higherBandCarrierAmplitude_cost_integrable d r D lam ℓ T i.property.1 i.val.2))
          (highPacketMarkWeight_measurable a b m r D q Cfr _
            (higherBandCarrierAmplitude_measurable d r D lam i.val.2))
          (hpos (.inr (.inr i))) F hF L hFbound
  exact sourceRow_activated_signed_action
    _
    (hF.comp (measurable_inl.comp (rowSigmaMk_measurable i))) (by grind)

section
attribute [local irreducible] highUnionSourceDensity highUnionSourceState historyMarkedAppend
theorem completeSourceCanonicalAction_eq_signed_first_action
    {d k D M q n : ℕ} [NeZero d] [NeZero k] [LinearOrder (HighWindowLabels d k)]
    (C) (hD : 3 ≤ D) (hq : 1 ≤ q)
    (hM : highCenterResolutionThreshold C ≤ M)
    (Cfr lam ℓ N μ) (hCfr : 1 ≤ Cfr) (hℓ : 0 < ℓ) (hℓN : ℓ < N)
    (j h)
    (x : Fin n → Covariate d) (hx : ∀ u, x u ∈ highTorusPatch d k j)
    (Φ) (hmΦ : Measurable Φ)
    (B) (hB : 0 ≤ B) (hΦ : ∀ v,
      ∑ γ, |v γ| ≤ Cfr⁻¹ → |Φ v| ≤ B) :
    let R := completeSourceRows C k D M q Cfr lam ℓ N μ
    ∫ e, highUnionActivation R (highCenterMix C) e*
      ((∏ u, highUnionSourceResetDensity C R j h e (x u))*
        Φ (highUnionSourceResetCoefficient C R j h e)) ∂highUnionLaw R (highCenterMix C) =
      completeSourceSignedFirstAction (C.densityLower+1/M)
        (C.densityUpper-1/M) lam ℓ N μ D M q Cfr
        (fun u => highLocalCoordinates d k j (x u))
        (fun u => highUnionSourceDensity C R h (x u)) ((highUnionSourceState C R h).2 j) Φ := by
  dsimp
  let ad := C.densityLower+1/M
  let bd := C.densityUpper-1/M
  let R := completeSourceRows C k D M q Cfr lam ℓ N μ
  let G := completeSourceRows_guards C k D M q hD hq hM Cfr lam ℓ N μ hCfr hℓ hℓN
  let c := (highUnionSourceState C R h).2 j
  let p := fun u => highUnionSourceDensity C R h (x u)
  let U := fun u => highLocalCoordinates d k j (x u)
  let O := fun e => (∏ u, highUnionSourceResetDensity C R j h e (x u))*
    Φ (highUnionSourceResetCoefficient C R j h e)
  have hmCoef :=
    measurable_pi_iff.mpr (highUnionSourceResetCoefficient_measurable C R G j h)
  have hOb (e) : ‖O e‖ ≤ C.densityUpper^n*B := by
    change |(∏ u, highUnionSourceResetDensity C R j h e _)*Φ _| ≤ _
    rw [abs_mul]
    exact mul_le_mul (finite_density_product_abs_bound _ C.densityUpper
      (lt_trans zero_lt_one C.one_lt_densityUpper).le
      fun u => highUnionSourceResetDensity_abs_le C R G j h e _)
      (hΦ _ (highUnionResponseReset_ball R Cfr (by linarith) G.vector_ball G.time_interval e c (highUnionSourceState_coefficient_ball C R G h j)))
      (abs_nonneg _) (pow_nonneg (lt_trans zero_lt_one C.one_lt_densityUpper).le n)
  have hreset (i) e (u) :
      highUnionSourceResetDensity C R j h (Sum.inl ⟨i,e⟩) (x u) =
      R.rowSlope j i e (x u)*p u+R.rowIntercept i e := by
    unfold highUnionSourceResetDensity highUnionSourceDensity
    rw [highUnionSourceState_append]
    change (if x u ∈ highTorusPatch d k j then R.rowSlope j i e _*_+R.rowIntercept i e else _) = _
    grind [highUnionSourceDensity]
  have hO (i) e :
      O (Sum.inl ⟨i,e⟩) = (∏ u, (R.rowSlope j i e (x u)*p u+R.rowIntercept i e))*
        Φ (coefficientReset c (R.rowVector i e) (R.rowTime i e)) := by
    simp [O, hreset, highUnionSourceResetCoefficient, highUnionResponseReset, highUnionResponseVector, highUnionResponseTime, c]
  rw [completeSourceUnion_signed_action C hD hq hM Cfr lam ℓ N μ hCfr hℓ hℓN O ((Finset.measurable_fun_prod _ fun u _ =>
    (highUnionSourceResetDensity_measurable C R G j h).comp
      (measurable_id.prodMk measurable_const)).mul (hmΦ.comp hmCoef))
    _ hOb]
  change ∑ i : SourceRowIndex d D M q ad bd Cfr lam ℓ N μ,
      ∫ᵛ e, O _ ∂<•sourceRowSignedMeasure d k D M q ad bd Cfr lam ℓ N μ i =
    completeSourceSignedFirstAction ad bd lam ℓ N μ D M q Cfr U p c Φ
  have hunit : ∫ᵛ e, O (Sum.inl ⟨Sum.inl FinePairRowTag.unit,e⟩)
      ∂<•sourceRowSignedMeasure d k D M q ad bd Cfr lam ℓ N μ _ =
      finePairUnitFirstAction ad bd D q Cfr p c Φ := by
    congr 1
    funext e
    rw [hO]
    apply congrArg fun t => t*Φ _
    congr! with u
    simp only [R, completeSourceRows, sourceRowData, sourceRowComponent, highUnionRowRestrict, finePairRowData, finePairRowSlope, finePairRowIntercept, highPacketSlope, highPacketIntercept, localDensityReset]
    ring
  have hcoarse : ∫ᵛ e, O (Sum.inl ⟨Sum.inl FinePairRowTag.coarse,e⟩)
      ∂<•sourceRowSignedMeasure d k D M q ad bd Cfr lam ℓ N μ _ =
      finePairCoarseFirstAction ad bd ℓ D q Cfr U p c Φ := by
    congr 1
    funext e
    rw [hO]
    apply congrArg fun t => t*Φ _
    congr! with u
    simp only [R, completeSourceRows, sourceRowData, sourceRowComponent, highUnionRowRestrict, finePairRowData, finePairRowSlope, finePairRowIntercept, highPacketSlope, highPacketIntercept, localDensityReset]
    ring
  have hfine : ∫ᵛ e, O (Sum.inl ⟨Sum.inl FinePairRowTag.fine,e⟩)
      ∂<•sourceRowSignedMeasure d k D M q ad bd Cfr lam ℓ N μ _ =
      finePairFineFirstAction ad bd ℓ N M q Cfr U p c Φ := by
    congr 1
    funext e
    rw [hO]
    apply congrArg fun t => t*Φ _
    congr! with u
    simp only [R, completeSourceRows, sourceRowData, sourceRowComponent, highUnionRowRestrict, finePairRowData, finePairRowSlope, finePairRowIntercept, finePairPacketSlope, finePairPacketIntercept, finePairDensityReset]
    ring
  have hsingle : ∫ᵛ e, O (Sum.inl ⟨Sum.inr _,e⟩)
      ∂<•sourceRowSignedMeasure d k D M q ad bd Cfr lam ℓ N μ (.inr (.inl ())) =
      singletonFirstAction ad bd D q Cfr p c Φ := by
    congr 1
    funext e
    rw [hO]
    apply congrArg fun t => t*Φ _
    congr! with u
    simp only [R, completeSourceRows, sourceRowData, sourceRowComponent, singletonRowData, highPacketSlope, highPacketIntercept, localDensityReset]
    ring
  have hhigher i :
      ∫ᵛ e, O (Sum.inl ⟨Sum.inr _,e⟩)
        ∂<•sourceRowSignedMeasure d k D M q ad bd Cfr lam ℓ N μ (.inr (.inr i)) =
      higherBandFirstAction ad bd lam ℓ (higherBandFamilyUpper d ℓ N μ i.val)
        (higherBandFamilyTarget i.val) (higherBandFamilyGuardDegree M i.val) D q Cfr i.val.2 U p c Φ := by
    congr 1
    funext e
    rw [hO]
    apply congrArg fun t => t*Φ _
    congr! with u
    simp only [R, completeSourceRows, sourceRowData, sourceRowComponent, higherBandFamilyComponent, higherBandRowData, highPacketSlope, highPacketIntercept, localDensityReset]
    ring
  have htags : (Finset.univ : Finset FinePairRowTag) = {.unit,.coarse,.fine} := by decide
  simp [htags]
  simp [hunit, hcoarse, hfine, hsingle, hhigher, completeSourceSignedFirstAction, finePairThreeRowFirstAction, add_assoc]
end

end

section
attribute [local irreducible] highUnionSourceDensity highUnionSourceState historyMarkedAppend
section
variable {d k D M q n : ℕ} [NeZero d] [NeZero k] [LinearOrder (HighWindowLabels d k)]
    (C : ModelConstants d) (hD : 3 ≤ D) (hq : 1 ≤ q)
    (hM : highCenterResolutionThreshold C ≤ (M : ℝ))
    (Cfr lam ℓ N μ : ℝ) (hCfr : 1 ≤ Cfr) (hℓ : 0 < ℓ) (hℓN : ℓ < N)
    (j : HighWindowLabels d k)
    (h : HistoryMarked (fun i j => j ∈ highNeighborLabels d k i)
      (HighUnionMark (SourceRowMark d D M q (C.densityLower+1/(M : ℝ))
        (C.densityUpper-1/(M : ℝ)) Cfr lam ℓ N μ)))
    (x : Fin n → Covariate d) (hx : ∀ u, x u ∈ highTorusPatch d k j)
    (a V η : ℝ) (ha : a ≠ 0) (g w : Fin n → ℝ)

local notation "R" => completeSourceRows C k D M q Cfr lam ℓ N μ
local notation "U" => fun u : Fin n => highLocalCoordinates d k j (x u)

variable (hp : ∀ v : HighFrameIndex d D → ℝ, (∑ γ, |v γ|) ≤ Cfr⁻¹ → ∀ u b,
    0 ≤ ternaryMass a (coefficientRegression η g w (fun u : Fin n => highLocalFrameFeature (D := D) k j (x u)) v u) V b)
include hD hq hM hCfr hℓ hℓN hx ha hp

theorem completeSourceRawNumerator_eq_canonical (y) :
    highMarkedLocalScoreNumerator (highUnionLaw R (highCenterMix C))
      (highUnionActivation R (highCenterMix C)) a V η
      (fun u => highUnionSourceDensity C R h (x u))
      (fun e u => highUnionSourceResetDensity C R j h e (x u))
      (highUnionSourceResetCoefficient C R j h) g w (fun u => highLocalFrameFeature k j (x u)) ((highUnionSourceState C R h).2 j) y =
      completeSourceRawNumerator (C.densityLower+1/M)
        (C.densityUpper-1/M) lam ℓ N μ D M q Cfr a V η U
        (fun u => highUnionSourceDensity C R h (x u)) g w ((highUnionSourceState C R h).2 j) y := by
  unfold highMarkedLocalScoreNumerator completeSourceRawNumerator
  rw [(by
    let Φ := fun v => highResponseProduct a V η g w (fun u => highLocalFrameFeature (D := D) k j (x u)) v y
    have hbΦ v (hv : ∑ γ, |v γ| ≤ Cfr⁻¹) : |Φ v| ≤ 1 :=
      highMarkedResponseProduct_abs_le_one a V η ha g w _ v (by grind) y
    have he := completeSourceCanonicalAction_eq_signed_first_action C hD hq hM Cfr lam ℓ N μ
      hCfr hℓ hℓN j h x hx Φ (highMarkedResponseProduct_measurable a V η _
      (by fun_prop) g w _ y) 1 (by norm_num) hbΦ
    grind [highMarkedResponseAction] : highMarkedResponseAction (highUnionLaw R (highCenterMix C))
    (highUnionActivation R (highCenterMix C)) a V η
    (fun e u => highUnionSourceResetDensity C R j h e (x u))
    (highUnionSourceResetCoefficient C R j h) g w (fun u => highLocalFrameFeature k j (x u)) y =
    completeSourceSignedFirstAction (C.densityLower+1/M)
      (C.densityUpper-1/M) lam ℓ N μ D M q Cfr U
      (fun u => highUnionSourceDensity C R h (x u)) ((highUnionSourceState C R h).2 j)
      fun v => highResponseProduct a V η g w (fun u => highLocalFrameFeature k j (x u)) v y)]
  rfl

end
end

section
attribute [local instance] Classical.propDecidable
section
attribute [local irreducible] highUnionSourceDensity highUnionSourceState historyMarkedAppend
structure HighFrameOriginalLocalGuards (d k D : ℕ) [NeZero k] (Cfr eta rho : ℝ)
    (c : HighWindowLabels d k → HighFrameIndex d D → ℝ) : Prop where
  amplitude_nonneg : 0 ≤ eta
  amplitude_half : eta ≤ rho/2
  coefficient_ball : ∀ j, (∑ γ, |c j γ|) ≤ Cfr⁻¹
  weight_abs : ∀ j x, |highPeriodicTensor d k j x| ≤ 1
  without_abs : ∀ j x, |highLocalFieldWithout d k D eta c j x| ≤ rho/2
  profile_abs : ∀ j (v : HighFrameIndex d D → ℝ), (∑ γ, |v γ|) ≤ Cfr⁻¹ →
    ∀ x, |∑ γ, highLocalFrameFeature k j x γ*v γ| ≤ 1
  regression_abs : ∀ j (v : HighFrameIndex d D → ℝ), (∑ γ, |v γ|) ≤ Cfr⁻¹ →
    ∀ x, |highLocalFieldWithout d k D eta c j x + eta*highPeriodicTensor d k j x*
      (∑ γ, highLocalFrameFeature k j x γ*v γ)| ≤ rho

theorem completeSource_original_local_guards [NeZero d]
    (C) (Q : LowSmoothnessTernaryConstants C) :
    ∃ Cfr0 eta0, 1 ≤ Cfr0 ∧ 0 < eta0 ∧
      ∀ k D M q : ℕ, ∀ (_ : NeZero k), ∀ (_ : LinearOrder (HighWindowLabels d k)),
      4 ≤ k → 3 ≤ D → 1 ≤ q → highCenterResolutionThreshold C ≤ M →
      ∀ Cfr lam ell N mu cf, Cfr0 ≤ Cfr → 0 < ell → ell < N → 0 ≤ cf →
      cf*(k : ℝ)^(-C.smoothness) ≤ eta0 →
      ∀ h,
      let R := completeSourceRows C k D M q Cfr lam ell N mu
      HighFrameOriginalLocalGuards d k D Cfr (cf*k^(-C.smoothness)) Q.ρ
        (highUnionSourceState C R h).2 := by
  obtain ⟨Cfr0,eta0,hfr0,heta0,hguards⟩ := (by
    obtain ⟨Cfr0,hfr0,hfield⟩ := highFrameField_original_model_bounds C
    use Cfr0,Q.ρ/(2*(2^d+1)),hfr0,div_pos Q.ρ_pos (by positivity)
    intro k D hk0 hk Cfr cf hfr hcf heta c hc
    let eta := cf*k^(-C.smoothness)
    have hen : 0 ≤ eta := by positivity
    have hamp : (2^d+1)*eta ≤ Q.ρ/2 := by
      have ht := (le_div_iff₀ (by positivity)).mp heta
      linarith
    have hehalf : eta ≤ Q.ρ/2 := by nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) d]
    have hP (j) : frameCoefficientL1 (highFramePolynomial (c j)) ≤ Cfr0⁻¹ := by
      apply (highFramePolynomial_coefficientL1_le _).trans
      exact (hc j).trans (by gcongr)
    have hw (j) (x) : |highPeriodicTensor d k j x| ≤ 1 := by
      rw [abs_of_nonneg (highPeriodicTensor_nonneg d k j x)]
      exact highPeriodicTensor_le_one d k (by omega) j x
    have hprof (j) (v : HighFrameIndex d D → ℝ) hv (x) :=
      highLocalFrameFeature_ball_abs_le_one k j x Cfr (hfr0.trans hfr) v hv
    have hterm (j) (v : HighFrameIndex d D → ℝ) (hv : ∑ γ, |v γ| ≤ Cfr⁻¹) (x) :
        |eta*highPeriodicTensor d k j x*∑ γ, highLocalFrameFeature k j x γ*v γ| ≤ eta := by
      rw [abs_mul,abs_mul,abs_of_nonneg hen]
      have ht := mul_le_mul (hw j x) (hprof j v hv x) (abs_nonneg _) (by simp)
      nlinarith
    have hg (j) (x) : |highLocalFieldWithout d k D eta c j x| ≤ Q.ρ/2 := by
      have hd := highFrameField_local_decomposition d k D hk eta c j x
      have he : highLocalFieldWithout d k D eta c j x =
          highFrameField d k eta (fun l => highFramePolynomial (c l)) x -
            eta*highPeriodicTensor d k j x*∑ γ, highLocalFrameFeature k j x γ*c j γ := by
        linarith
      exact he ▸ (abs_sub _ _).trans ((add_le_add ((hfield k hk0 hk cf hcf _ hP).1 x) (hterm j _ (hc j) x)).trans
        (by linarith))
    use hen,hehalf,hc,hw,hg,hprof
    intro j v hv x
    exact (abs_add_le _ _).trans (by linarith [hg j x, hterm j v hv x]) : ∃ Cfr0 eta0, 1 ≤ Cfr0 ∧ 0 < eta0 ∧
    ∀ k D : ℕ, ∀ (_ : NeZero k), 4 ≤ k → ∀ Cfr cf,
    Cfr0 ≤ Cfr → 0 ≤ cf → cf*(k : ℝ)^(-C.smoothness) ≤ eta0 →
    ∀ c,
    (∀ j, ∑ γ, |c j γ| ≤ Cfr⁻¹) →
    HighFrameOriginalLocalGuards d k D Cfr (cf*k^(-C.smoothness)) Q.ρ c)
  use Cfr0,eta0,hfr0,heta0
  intro k D M q hk0 horder hk hD hq hM Cfr lam ell N mu cf hfr hell hellN hcf heta h
  exact hguards k D hk0 hk Cfr cf hfr hcf heta _
    (highUnionSourceState_coefficient_ball C (completeSourceRows C k D M q Cfr lam ell N mu) (completeSourceRows_guards C k D M q hD hq hM Cfr lam ell N mu
    (hfr0.trans hfr) hell hellN) h)

end

section
attribute [local irreducible] highUnionSourceDensity highUnionSourceState historyMarkedAppend
theorem completeSource_original_response_exact_and_low_counts [NeZero d]
    (C) (Q : LowSmoothnessTernaryConstants C) :
    ∃ Cfr0 eta0, 1 ≤ Cfr0 ∧ 0 < eta0 ∧
      ∀ k D M q : ℕ, ∀ (_ : NeZero k), ∀ (_ : LinearOrder (HighWindowLabels d k)),
      4 ≤ k → 3 ≤ D → 1 ≤ q → highCenterResolutionThreshold C ≤ M →
      ∀ Cfr lam ell N mu cf, Cfr0 ≤ Cfr → 0 < ell → ell < N → 0 ≤ cf →
      cf*(k : ℝ)^(-C.smoothness) ≤ eta0 →
      ∀ V, |V-Q.v| ≤ Q.ρ → ∀ j,
      ∀ h,
      ∀ n, ∀ x, (∀ i, x i ∈ highTorusPatch d k j) →
      ∀ y,
      let R := completeSourceRows C k D M q Cfr lam ell N mu
      let eta := cf*k^(-C.smoothness)
      let c := (highUnionSourceState C R h).2
      highUnionSourceMarkedNumerator C R n Q.a V eta j h x y =
        completeSourceRawNumerator (C.densityLower+1/M) (C.densityUpper-1/M)
          lam ell N mu D M q Cfr Q.a V eta (fun i => highLocalCoordinates d k j (x i))
          (fun i => highUnionSourceDensity C R h (x i))
          (fun i => highLocalFieldWithout d k D eta c j (x i))
          (fun i => highPeriodicTensor d k j (x i)) (c j) y ∧
        (n ≤ 1 → highUnionSourceMarkedNumerator C R n Q.a V eta j h x y = 0) := by
  obtain ⟨Cfr0,eta0,hfr0,heta0,hguards⟩ := completeSource_original_local_guards C Q
  use Cfr0,eta0,hfr0,heta0
  intro k D M q hk0 horder hk hD hq hM Cfr lam ell N mu cf hfr hell hellN hcf heta V hV j h n x hx y
  let R := completeSourceRows C k D M q Cfr lam ell N mu
  let eta := cf*k^(-C.smoothness)
  let U := fun i => highLocalCoordinates d k j (x i)
  let p := fun i => highUnionSourceDensity C R h (x i)
  let g := fun i => highLocalFieldWithout d k D eta (highUnionSourceState C R h).2 j (x i)
  let w := fun i => highPeriodicTensor d k j (x i)
  have hfr1 := hfr0.trans hfr
  have H := hguards k D M q hk0 horder hk hD hq hM Cfr lam ell N mu cf hfr hell hellN hcf heta h
  have hmass (v : HighFrameIndex d D → ℝ) hv i b := by
    exact Q.c_pos.le.trans (((Q.legal _ V (H.regression_abs j v hv (x i)) hV).2.2.1 b))
  have he := completeSourceRawNumerator_eq_canonical C hD hq hM Cfr lam ell N mu
    hfr1 hell hellN j h x hx Q.a V eta Q.a_pos.ne' g w hmass y
  change highUnionSourceMarkedNumerator C R n Q.a V eta j h x y =
    completeSourceRawNumerator _ _ lam ell N mu D M q Cfr Q.a V eta U p g w _ y at he
  use he
  intro hn
  rw [he]
  have ha := high_source_interval_numeric C _ hM
  have hp i :=
    highUnionSourceDensity_interval C R (completeSourceRows_guards C k D M q hD hq hM Cfr lam ell N mu hfr1 hell hellN) h (x i)
  have hU i r : |U i r| ≤ 2 :=
    (highLocalCoordinates_abs_le_one d k j _ r).trans (by norm_num)
  have hcases : n = 0 ∨ n = 1 := by omega
  rcases hcases with rfl | rfl
  · exact completeSourceRawNumerator_count_zero _ _ lam ell N mu ha.1 ha.2 D M q (by omega)
      Cfr Q.a V eta U p g w _ y
  · exact completeSourceRawNumerator_count_one _ _ lam ell N mu ha.1 ha.2 D M q (by omega) hq
      Cfr Q.a V eta (by linarith) U hU p g w hp _ y
end

section
attribute [local irreducible] highUnionSourceDensity highUnionSourceState historyMarkedAppend

end

section
open Function
def highAffineChart (d k : ℕ) (z : Fin d → ℤ) (x : Covariate d) : Covariate d :=
  fun r => k * x r - z r

def highPatchWrapLift (j : HighWindowLabels d k) (b : Fin d → Bool) : Fin d → ℤ :=
  fun r => if b r then (j r).val+k else (j r).val

theorem highLocalCoordinates_eq_affine_on_patch [NeZero k] (hk : 4 ≤ k)
    (j) (hx : x ∈ highTorusPatch d k j)
    (z) (hz : ∀ r, z r=j r)
    (hc : ∀ r, |k*x r-z r| < 1) :
    highLocalCoordinates d k j x = highAffineChart d k z x := by
  funext r
  have he : highChartLift k (j r) (x r) = (z r) := by
    have hk4 : (4 : ℝ) ≤ k := by simp_all
    obtain ⟨t, ht⟩ := (ZMod.intCast_eq_iff k (z r) (j r)).mp (hz r)
    have htR : (z r) = (j r).val + (k : ℝ) * t := by simp_all
    have harg : k * ((x r) - (j r).val / k + 1/2) =
        k * (x r) - (j r).val + k/2 := by field_simp
    have hbounds := abs_lt.mp (hc r)
    have hf : Int.floor ((x r) - (j r).val / k + 1/2) = t := by
      apply Int.floor_eq_iff.mpr
      constructor
      all_goals nlinarith
    grind [highChartLift]
  grind [highLocalCoordinates, highLocalCoordinate, highRawChartCoordinate, highAffineChart]

theorem highLocalCoordinates_patch_mem_box [NeZero k] (hk : 4 ≤ k)
    (j) (hx : x ∈ highTorusPatch d k j) :
    highLocalCoordinates d k j x ∈ spatialPatchBox d := by
  obtain ⟨z, hz, hc⟩ := hx
  rw [highLocalCoordinates_eq_affine_on_patch hk j (by tauto) z hz hc]
  constructor <;> intro r
  · exact (abs_lt.mp (hc r)).1.le
  · exact (abs_lt.mp (hc r)).2.le

end

end

def highPatchProductChart {I : Type*} (d k) (j : HighWindowLabels d k)
    (x : I → Covariate d) : I → Covariate d := fun i => highLocalCoordinates d k j (x i)

theorem highPatchProductChart_measurable (d k j) :
    Measurable (highPatchProductChart (I := I) d k j) :=
  measurable_pi_iff.mpr fun i => (highLocalCoordinates_measurable d k j).comp (measurable_pi_apply i)

/-- The true iid product-chart law is dominated by the cardinal power of
its one-point Jacobian bound. -/
theorem highPatchProductChart_map_le [Fintype I] [NeZero k]
    (hk : 4 ≤ k) (j) :
    Measure.map (highPatchProductChart d k j)
      (Measure.pi fun _ => (cubeVolume d).restrict (highTorusPatch d k j)) ≤
    ENNReal.ofReal (((2/k)^d)^Fintype.card I) •
      Measure.pi fun _ : I => volume.restrict (spatialPatchBox d) := by
  letI := cubeVolume_isProbability d
  letI := (volume.restrict (spatialPatchBox d)).smul_finite
    (c := ENNReal.ofReal ((2/k)^d)) ENNReal.ofReal_ne_top
  change Measure.map (fun x : I → Covariate d => fun i => highLocalCoordinates d k j _) _ ≤ _
  rw [Measure.pi_map_pi fun _ => (highLocalCoordinates_measurable d k j).aemeasurable]
  have finite_pi_measure_mono (μ ν : (i' : I) → Measure ((fun i => Covariate d) i')) (h : ∀ i', μ i' ≤ ν i') : Measure.pi μ ≤ Measure.pi ν := by
    have ho : OuterMeasure.pi (fun i' => (μ i').toOuterMeasure) ≤
        OuterMeasure.pi fun i' => (ν i').toOuterMeasure := by
      apply OuterMeasure.le_pi.mpr
      intro S hS
      exact (OuterMeasure.pi_pi_le _ S).trans (Finset.prod_le_prod fun i' _ => h i' _)
    apply Measure.le_iff.mpr
    intro S hS
    rw [Measure.pi_def, toMeasure_apply _ _ hS, Measure.pi_def, toMeasure_apply _ _ hS]
    gcongr
  exact (finite_pi_measure_mono _ _ fun _ => (by
    have hbox : MeasurableSet (spatialPatchBox d) := measurableSet_Icc
    apply Measure.le_iff.mpr
    intro S hS
    have hcover : (highLocalCoordinates d k j ⁻¹' S ∩ highTorusPatch d k j) ∩ unitCube d ⊆
        ⋃ b : Fin d → Bool, highAffineChart d k (highPatchWrapLift j b) ⁻¹' (S ∩ spatialPatchBox d) := by
      intro x hx
      obtain ⟨z, hz, hc⟩ := hx.1.2
      have hzcase r : ∃ b : Bool,
          z r = if b then (j r).val+(k : ℤ) else (j r).val := by
        rcases (by
          have hx := (hx.2 r)
          have hkR : (0 : ℝ) < k := by positivity
          have hkv : ((j r).val : ℤ) < k := by grind
          obtain ⟨q, hq⟩ := (ZMod.intCast_eq_iff k (z r) (j r)).mp (hz r)
          have hzz : 0 ≤ (z r) ∧ (z r) ≤ k := by
            have hh := abs_lt.mp (hc r)
            have hzL : (-1 : ℝ) < (z r) := by nlinarith [mul_nonneg hkR.le hx.1]
            have hzU : ((z r) : ℝ) < k+1 := by nlinarith [mul_le_mul_of_nonneg_left hx.2 hkR.le]
            have hzLZ := by exact_mod_cast hzL
            have hzUZ := by exact_mod_cast hzU
            omega
          have hqcases : q = 0 ∨ q = 1 := by
            have hqL : 0 ≤ q := by
              nlinarith
            have hqU : q ≤ 1 := by
              nlinarith
            omega
          grind : (z r) = (j r).val ∨ (z r) = (j r).val+k) with h | h
        all_goals simp_all
      choose b hb using hzcase
      have hzb : z = highPatchWrapLift j b := by funext r; exact hb r
      have he := highLocalCoordinates_eq_affine_on_patch hk j hx.1.2 z hz hc
      apply Set.mem_iUnion.mpr
      grind [highLocalCoordinates_patch_mem_box]
    rw [Measure.map_apply (highLocalCoordinates_measurable d k j) hS, Measure.restrict_apply ((highLocalCoordinates_measurable d k j) hS), cubeVolume, Measure.restrict_apply (((highLocalCoordinates_measurable d k j) hS).inter
        (highTorusPatch_measurableSet d k j)), Measure.smul_apply, Measure.restrict_apply hS]
    calc
      _ ≤ _ := measure_mono hcover
      _ ≤ _ :=
        measure_iUnion_le _
      _ = ∑ b : Fin d → Bool,
          ENNReal.ofReal _ * volume (S ∩ spatialPatchBox d) := by
        rw [tsum_fintype]
        congr! with b
        rw [← Measure.map_apply ((by unfold highAffineChart; fun_prop)) (hS.inter hbox),
          (by
            let f : Covariate d →ₗ[ℝ] Covariate d := (k : ℝ) • LinearMap.id
            have hdet : LinearMap.det f = k^d := by
              simp [f]
            have heq : highAffineChart d k (highPatchWrapLift j b) = (fun x : Covariate d => (fun r => -((highPatchWrapLift j b) r : ℝ)) + x) ∘ f := by
              funext x r
              simp [highAffineChart, f]
              ring
            rw [heq, ← Measure.map_map (by fun_prop) (by fun_prop), Real.map_linearMap_volume_pi_eq_smul_volume_pi
              (by rw [hdet]; positivity), hdet,
              Measure.map_smul _ (by fun_prop), map_add_left_eq_self]
            simp : Measure.map (highAffineChart d k (highPatchWrapLift j b)) volume =
            ENNReal.ofReal (k^d)⁻¹ • volume), Measure.smul_apply, smul_eq_mul]
      _ = _ := by
        simp
        rw [← mul_assoc]
        have ht : 2^d = ENNReal.ofReal (2^d) := by
          simp
        rw [ht, ← ENNReal.ofReal_mul (by positivity)]
        ring : Measure.map (highLocalCoordinates d k j)
    ((cubeVolume d).restrict (highTorusPatch d k j)) ≤
    ENNReal.ofReal ((2 / k)^d) • volume.restrict (spatialPatchBox d))).trans_eq (by
      rw [spatialPi_const_smul, ← ENNReal.ofReal_pow (by positivity)])

theorem raw_joint_fisher_integrable_bound
    [MeasurableSpace Ω] [MeasurableSpace Z]
    (ν) [IsFiniteMeasure ν] (μ) [SFinite μ]
    (c) (hc : ∀ ω, 0 < c ω) (hci : Integrable c ν)
    (L D) (hL : Measurable (Function.uncurry L))
    (hD : Measurable (Function.uncurry D)) (hpos : ∀ ω z, 0 < L ω z)
    (B) (hB : 0 ≤ B)
    (hscore : ∀ ω, Integrable (fun z => (D ω z / L ω z) ^ 2)
      (μ.withDensity fun z => ENNReal.ofReal (L ω z / c ω)))
    (hbound : ∀ ω, ∫ z, (D ω z / L ω z) ^ 2
      ∂μ.withDensity (fun z => ENNReal.ofReal (L ω z / c ω)) ≤ B) :
    Integrable (fun z : Ω × Z => D z.1 z.2 ^ 2 / L z.1 z.2) (ν.prod μ) ∧
    ∫ z : Ω × Z, D z.1 z.2 ^ 2 / L z.1 z.2 ∂ν.prod μ ≤ (∫ ω, c ω ∂ν) * B := by
  let W : Ω × Z → ℝ := fun z => D z.1 z.2 ^ 2 / L z.1 z.2
  have hW : Measurable W := by fun_prop
  have normalized_likelihood_score_square_transfer (c) (hc : 0 < c) (L D : Z → ℝ) (hL : Measurable L) (hpos : ∀ z, 0 < L z) : (Integrable (fun z => (D z / L z) ^ 2)
    (μ.withDensity fun z => ENNReal.ofReal (L z / c)) ↔
      Integrable (fun z => D z ^ 2 / L z) μ) ∧
  ∫ z, (D z / L z) ^ 2 ∂μ.withDensity (fun z => ENNReal.ofReal (L z / c)) =
    c⁻¹ * ∫ z, D z ^ 2 / L z ∂μ := by
    have hf : Measurable fun z => ENNReal.ofReal (L z / c) :=
      by fun_prop
    have he z : (ENNReal.ofReal (L z / c)).toReal * (D z / L z) ^ 2 =
        c⁻¹ * (D z ^ 2 / L z) := by
      rw [ENNReal.toReal_ofReal (div_nonneg (by grind) hc.le)]
      grind
    constructor
    · rw [integrable_withDensity_iff_integrable_smul' hf
        (by simp)]
      simp [he]
      exact integrable_const_mul_iff (isUnit_iff_ne_zero.mpr (inv_ne_zero hc.ne')) _
    · have hi := integral_withDensity_eq_integral_toReal_smul (μ := μ) hf
        (by simp) fun z => (D z / L z) ^ 2
      change ∫ z, (D z / L z) ^ 2 ∂μ.withDensity _ =
        ∫ z, (ENNReal.ofReal _).toReal * (D z / L z) ^ 2 ∂μ at hi
      rw [hi]
      simp_rw [he]
      exact integral_const_mul _ _
  have hWi ω :=
    (normalized_likelihood_score_square_transfer _ (hc ω) _ _
      hL.of_uncurry_left (hpos ω)).1.mp (hscore ω)
  have hWn ω z : 0 ≤ W (ω, z) := div_nonneg (sq_nonneg _) (by grind)
  have he ω : ∫ z, W (ω, z) ∂μ = c ω *
      ∫ z, (D ω z / L ω z) ^ 2 ∂μ.withDensity fun z => ENNReal.ofReal (L ω z / c ω) := by
    have hs := (normalized_likelihood_score_square_transfer _ (hc ω) _ (D ω)
      hL.of_uncurry_left (hpos ω)).2
    grind
  have hnorm ω : ∫ z, ‖W (ω, z)‖ ∂μ ≤ c ω * B := by
    have heNorm : (fun z => ‖W (ω, z)‖) = fun z => W (ω, z) := by
      funext z
      simp_all
    simp_all
  have hnormMeas : AEStronglyMeasurable (fun ω => ∫ z, ‖W _‖ ∂μ) ν :=
    hW.stronglyMeasurable.norm.integral_prod_right'.aestronglyMeasurable
  have hnormI := by
    apply (hci.mul_const B).mono' hnormMeas
    apply Filter.Eventually.of_forall
    intro ω
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    grind
  have hWI : Integrable W (ν.prod μ) :=
    (integrable_prod_iff hW.aestronglyMeasurable).mpr
      ⟨Filter.Eventually.of_forall hWi, hnormI⟩
  use hWI
  rw [integral_prod _ hWI]
  exact LE.le.trans_eq (by
      apply integral_mono_ae hWI.integral_prod_left (hci.mul_const B)
      apply Filter.Eventually.of_forall
      simp_all) (integral_mul_const _ _)

theorem high_raw_joint_fisher_integrable_bound [MeasurableSpace Ω]
     (ν) [IsProbabilityMeasure ν] (n a V p F hp hF aRaw bRaw) (haRaw : 0 < aRaw)
    (hraw : ∀ ω x, aRaw ≤ p ω x ∧ p ω x ≤ bRaw)
    (hq : ∀ ω x y, 0 < ternaryMass a (F ω x) V y)
    (D : Ω → (Fin n → Covariate d) × (Fin n → Fin 3) → ℝ)
    (hD : Measurable (Function.uncurry D)) (B) (hB : 0 ≤ B)
    (hscore : ∀ ω, Integrable (fun z => (D ω z / highRawSampleLikelihood n a V (p ω) (F ω) z) ^ 2)
      (highSampleIndexKernel n a V p F hp hF ω))
    (hbound : ∀ ω, ∫ z, (D ω z / highRawSampleLikelihood n a V (p ω) (F ω) z) ^ 2
      ∂highSampleIndexKernel n a V p F hp hF ω ≤ B) :
    Integrable (fun z => D z.1 z.2 ^ 2 / highRawSampleLikelihood n a V (p z.1) (F z.1) z.2)
      (ν.prod (highSampleReference d n)) ∧
    ∫ z, D z.1 z.2 ^ 2 / highRawSampleLikelihood n a V (p z.1) (F z.1) z.2
      ∂ν.prod (highSampleReference d n) ≤
      massPowerNormalizer ν (fun ω => highRawDensityMass (p ω)) n * B := by
  let c := fun ω => highRawDensityMass (p ω) ^ n
  have hmBound ω :=
    highRawDensityMass_mem_Icc (p ω) hp.of_uncurry_left aRaw bRaw haRaw
      (by simp_all)
  have hm ω : 0 < highRawDensityMass (p ω) := by grind
  have hc := fun ω => pow_pos (hm ω) n
  have hcm := (highRawDensityMass_joint_measurable p hp).pow_const n
  have hci : Integrable c ν := by
    apply (integrable_const _).mono' hcm.aestronglyMeasurable
    apply Filter.Eventually.of_forall
    intro ω
    rw [Real.norm_eq_abs, abs_of_nonneg (by grind)]
    exact pow_le_pow_left₀ (by grind) (hmBound ω).2 n
  have he ω : highSampleIndexKernel n a V p F hp hF ω =
      (highSampleReference d n).withDensity fun z =>
        ENNReal.ofReal (highRawSampleLikelihood n a V (p ω) (F ω) z / c ω) := by
    rw [highSampleIndexKernel_apply]
    congr 1
    funext z
    congr 1
    apply (eq_div_iff (by grind)).mpr
    have highSampleLikelihood_mass_cancellation (p) (hm : highRawDensityMass p ≠ 0) : highRawDensityMass p ^ n * highSampleLikelihood n a V p (F ω) z =
      highRawSampleLikelihood n a V p (F ω) z := by
      simp [highSampleLikelihood, highRawSampleLikelihood, Finset.prod_mul_distrib]
      field_simp
    simpa [mul_comm] using
      highSampleLikelihood_mass_cancellation _ (by grind)
  exact raw_joint_fisher_integrable_bound ν (highSampleReference d n) c hc hci
    (fun ω => highRawSampleLikelihood n a V (p ω) (F ω)) D
    (highRawSampleLikelihood_joint_measurable n a V p F hp hF) hD
    (fun ω z => Finset.prod_pos (fun i _ => mul_pos
      (by grind) (by grind))) B hB
    (fun ω => by measurability)
    (fun ω => by simp_all)

def finiteResponseSquareEnergy [MeasurableSpace α] (n a V) (F : α → ℝ) (S : (Fin n → α) × (Fin n → Fin 3) → ℝ)
    (x) :=
  ∑ y : Fin n → Fin 3, (∏ i, ternaryMass a (F (x i)) V (y i)) * S (x, y) ^ 2

theorem response_sample_square_integrable_integral [MeasurableSpace α]
    (n μ) [SFinite μ] (a V) (ha : a ≠ 0)
    (F hF) (hq : ∀ x y, 0 ≤ ternaryMass a (F x) V y)
    (S : (Fin n → α) × (Fin n → Fin 3) → ℝ) (hS : Measurable S)
    (hE : Integrable (finiteResponseSquareEnergy n a V F S) μ) :
    Integrable (fun z => S z ^ 2) (μ.compProd (responseSampleIndexKernel n a V F hF)) ∧
    ∫ z, S z ^ 2 ∂μ.compProd (responseSampleIndexKernel n a V F hF) =
      ∫ x, finiteResponseSquareEnergy n a V F S x ∂μ := by
  let _ := responseSampleIndexKernel_markov n a V F hF ha hq
  have he x : ∫ y, ‖S (x, y) ^ 2‖ ∂responseSampleIndexKernel n a V F hF x =
      finiteResponseSquareEnergy n a V F S x := by
    simp_rw [Real.norm_eq_abs, abs_sq]
    exact responseSampleIndexKernel_integral n a V F hF x (by grind) _
  have hi : Integrable (fun z => S z ^ 2) (μ.compProd (responseSampleIndexKernel n a V F hF)) := by
    apply (Measure.integrable_compProd_iff (by fun_prop)).mpr
    simp_all
  rw [Measure.integral_compProd hi]
  simp_all

section
variable {E : Type*} [MeasurableSpace E]

def highFrameFullMarkedScore (d k D n) [NeZero k]
    (π activation a V η p)
    (pReset : HighWindowLabels d k → E → Covariate d → ℝ)
    (cReset c)
    (z : (Fin n → Covariate d) × (Fin n → Fin 3)) :=
  ∑ j, highFrameMarkedScore d k D n π activation a V η (p ∘ z.1)
    (fun j e => pReset j e ∘ z.1) cReset c z.1 j z.2

end

section
attribute [local instance] Classical.propDecidable
section
attribute [local irreducible] highUnionSourceDensity highUnionSourceState historyMarkedAppend
  highUnionSourceRegression highHistoryLikelihoodScore highSampleIndexKernel
variable {d k D : ℕ} {I : Type*} [Fintype I] {E : I → Type*}
    [∀ i, MeasurableSpace (E i)] [∀ i, StandardBorelSpace (E i)]
    [NeZero k] [LinearOrder (HighWindowLabels d k)]
    (C : ModelConstants d) (R : HighUnionRowData d k D I E)
    {M Cfr : ℝ} (G : HighUnionSourceGuards C M Cfr R)
    (hpos : ∀ i, 0 < R.rowMass i)

def highUnionSourceRawNumerator (r a V η h j x y) :=
  highMarkedSampleNumerator r (highUnionLaw R (highCenterMix C))
    (highUnionActivation R (highCenterMix C)) a V η (highUnionSourceDensity C R h)
    (highUnionSourceResetDensity C R j h) (highUnionSourceResetCoefficient C R j h)
    (highLocalFieldWithout d k D η (highUnionSourceState C R h).2 j)
    (highPeriodicTensor d k j) (fun x => highLocalFrameFeature k j x)
    ((highUnionSourceState C R h).2 j) x y

include G hpos in
/-- The genuine sample-kernel score has square integrability and the
original factorial spatial budget, derived from local raw numerators. -/
theorem highUnionSource_sample_fisher_bound (n : ℕ) (hk : 4 ≤ k)
    (a V η cMass : ℝ) (ha : a ≠ 0) (hcMass : 0 < cMass)
    (hq : ∀ h x y, cMass ≤ ternaryMass a (highUnionSourceRegression C R η h x) V y)
    (hDensity : ∀ j h (x : Fin n → Covariate d),
      (∫ e, highUnionActivation R (highCenterMix C) e *
        ∏ i, highUnionSourceResetDensity C R j h e (x i) ∂highUnionLaw R (highCenterMix C)) = 0)
    (h : HistoryMarked (fun i j => j ∈ highNeighborLabels d k i) (HighUnionMark E))
    (H : HighWindowLabels d k → (r : ℕ) → (Fin r → Covariate d) → ℝ)
    (hH : ∀ j r, Integrable (H j r) (Measure.pi (fun _ : Fin r => volume.restrict (spatialPatchBox d))))
    (hH0 : ∀ j r u, 0 ≤ H j r u)
    (hdom : ∀ j r x, (∀ i, x i ∈ highTorusPatch d k j) →
      selectedRawSquareEnergy (highUnionSourceRawNumerator C R r a V η h j) x ≤
        H j r (highPatchProductChart d k j x)) :
    let hp := highUnionSourceDensity_joint_measurable C R G
    let hF := highUnionSourceRegression_joint_measurable C R G η
    let S := highHistoryLikelihoodScore (fun i j => j ∈ highNeighborLabels d k i)
      (fun {_ _} h => highNeighborLabels_symmetric d k _ _ h)
      (highUnionLaw R (highCenterMix C)) (highUnionActivation R (highCenterMix C))
      n a V η (highUnionSourceDensity C R) (highUnionSourceRegression C R η) h
    Integrable (fun z => S z ^ 2)
      (highSampleIndexKernel n a V (highUnionSourceDensity C R) (highUnionSourceRegression C R η) hp hF h) ∧
    (∫ z, S z ^ 2 ∂highSampleIndexKernel n a V
      (highUnionSourceDensity C R) (highUnionSourceRegression C R η) hp hF h) ≤
      (3 ^ d : ℕ) * ∑ j : HighWindowLabels d k, ∑ r ∈ Finset.range (n + 1),
        ((n : ℝ) * highFixedScoreDenominator C.densityLower cMass * (2 / (k : ℝ)) ^ d) ^ r /
          (r.factorial : ℝ) * ∫ u, H j r u
            ∂Measure.pi (fun _ : Fin r => volume.restrict (spatialPatchBox d)) := by
  letI := highUnionSourceLaw_probability C R G
  let π := highUnionLaw R (highCenterMix C)
  let act := highUnionActivation R (highCenterMix C)
  let p := highUnionSourceDensity C R
  let F := highUnionSourceRegression C R η
  have hp : Measurable (Function.uncurry p) := highUnionSourceDensity_joint_measurable C R G
  have hF : Measurable (Function.uncurry F) := highUnionSourceRegression_joint_measurable C R G η
  have ham := highUnionActivation_measurable R G.activation_measurable (highCenterMix C)
  have hai : Integrable act π := Integrable.of_bound ham.aestronglyMeasurable
    _
    (Filter.Eventually.of_forall fun e => highUnionSourceActivation_bound C R G hpos e)
  let c := (highUnionSourceState C R h).2
  let Fh := highFrameField d k η fun l => highFramePolynomial (c l)
  have hFh_eq : F h = Fh := by
    grind [highUnionSourceRegression]
  have hreg j e x y :
      highMarkedResponseMass a V η (highLocalFieldWithout d k D η c j)
        (highPeriodicTensor d k j) (fun x => highLocalFrameFeature k j x)
        (highUnionSourceResetCoefficient C R j h e) x y =
      ternaryMass a (F (historyMarkedAppend
        _
        (fun {_ _} h => highNeighborLabels_symmetric d k _ _ h) j (h,e)) x) V y := by
    exact congrArg (fun t => ternaryMass a t V y) (congrFun (highUnionSourceRegression_append C R 1 hk η j h e fun _ => x) 0)
  have high_frame_complete_design_spatial_series (π) [∀ j, SFinite (π j)] (activation) (hAct : ∀ j, Measurable (activation j)) (hActI : ∀ j, Integrable (activation j) (π j)) (p) (hp : Measurable p) (hraw : ∀ x', C.densityLower ≤ p x' ∧ p x' ≤ C.densityUpper) (pReset) (hReset : ∀ j, Measurable (Function.uncurry (pReset j))) (hBound : ∀ j e x', |pReset j e x'| ≤ C.densityUpper) (hOutside : ∀ j e x', x' ∉ highTorusPatch d k j → pReset j e x' = p x') (cReset : HighWindowLabels d k → (HighUnionMark E) → HighFrameIndex d D → ℝ) (hcReset : ∀ j γ, Measurable fun e => cReset j e γ) (hqReset : ∀ j e x' y', 0 ≤ highMarkedResponseMass a V η
      (highLocalFieldWithout d k D η c j) (highPeriodicTensor d k j)
      (fun x' => highLocalFrameFeature k j x') (cReset j e) x' y') (hDensity : ∀ j (x' : Fin n → Covariate d),
      ∫ e, activation j e * ∏ i, pReset j e (x' i) ∂π j = 0) (hdom : ∀ j r x', (∀ i, x' i ∈ highTorusPatch d k j) →
      selectedRawSquareEnergy (highMarkedSampleNumerator r (π j) (activation j) a V η p (pReset j)
        (cReset j) (highLocalFieldWithout d k D η c j) (highPeriodicTensor d k j)
          (fun x' => highLocalFrameFeature k j x') (c j)) x' ≤ H j r (highPatchProductChart d k j x')) : let F := highFrameField d k η fun l => highFramePolynomial (c l)
  let hF : Measurable F := (highFrameField_contDiff d k η _).continuous.measurable
  let S := highFrameFullMarkedScore d k D n π activation a V η p pReset cReset c
  Integrable (fun z => S z ^ 2) ((Measure.pi fun _ => highNormalizedDesignLaw p).compProd
    (responseSampleIndexKernel n a V F hF)) ∧
  ∫ z, S z ^ 2 ∂(Measure.pi fun _ => highNormalizedDesignLaw p).compProd
    (responseSampleIndexKernel n a V F hF) ≤
    (3 ^ d : ℕ) * ∑ j : HighWindowLabels d k, ∑ r ∈ Finset.range (n + 1),
      (n * highFixedScoreDenominator C.densityLower cMass * (2 / k) ^ d) ^ r /
        r.factorial * ∫ u, H j r u
          ∂Measure.pi fun _ => volume.restrict (spatialPatchBox d) := by
    have hq := (by
      change ∀ x y, cMass ≤ ternaryMass a (Fh x) V y
      rw [← hFh_eq]
      grind)
    let F := highFrameField d k η fun l => highFramePolynomial (c l)
    have hF : Measurable F := (highFrameField_contDiff d k η _).continuous.measurable
    let S := highFrameFullMarkedScore d k D n π activation a V η p pReset cReset c
    let μ := Measure.pi fun _ : Fin n => highNormalizedDesignLaw p
    let _ := high_normalized_design_probability p hp C.densityLower C.densityUpper C.densityLower_pos (Filter.Eventually.of_forall hraw)
    let Eglobal := finiteResponseSquareEnergy n a V F S
    let Elocal j := highMarkedSampleConditionalEnergy n (π j) (activation j)
      a V η p (pReset j) (cReset j) (highLocalFieldWithout d k D η c j)
        (highPeriodicTensor d k j) (highLocalFrameFeature k j) (c j)
    have hqLocal j x' y' :
        cMass ≤ highMarkedResponseMass a V η (highLocalFieldWithout d k D η c j)
          (highPeriodicTensor d k j) (highLocalFrameFeature k j) (c j) x' y' := by
      unfold highMarkedResponseMass
      rw [← highFrameField_local_decomposition d k D hk η c j x']
      grind
    have high_marked_original_design_spatial_series (j π) [SFinite π] (activation) (hAct : Measurable activation) (pReset) (hpReset : Measurable (Function.uncurry pReset)) (cReset : (HighUnionMark E) → (HighFrameIndex d D) → ℝ) (hcReset : ∀ γ, Measurable fun e => cReset e γ) (g w) (hg : Measurable g) (hw : Measurable w) (φ) (hφ : ∀ γ, Measurable fun x' => φ x' γ) (c) (hq : ∀ x' y', cMass ≤ highMarkedResponseMass a V η g w φ c x' y') (hwo : ∀ x', x' ∉ highTorusPatch d k j → w x' = 0) (hro : ∀ e x', x' ∉ highTorusPatch d k j → pReset e x' = p x') (H : (r : ℕ) → (Fin r → Covariate d) → ℝ) (hH : ∀ r, Integrable (H r) (Measure.pi fun _ => volume.restrict (spatialPatchBox d))) (hH0 : ∀ r u, 0 ≤ H r u) (hdom : ∀ r x', (∀ i, x' i ∈ highTorusPatch d k j) →
        selectedRawSquareEnergy (highMarkedSampleNumerator r π activation a V η p pReset cReset g w φ c) x' ≤
          H r (highPatchProductChart d k j x')) : Integrable (highMarkedSampleConditionalEnergy n π activation a V η p pReset cReset g w φ c)
      (Measure.pi fun _ => highNormalizedDesignLaw p) ∧
    ∫ x', highMarkedSampleConditionalEnergy n π activation a V η p pReset cReset g w φ c x'
      ∂Measure.pi (fun _ => highNormalizedDesignLaw p) ≤
      ∑ r ∈ Finset.range (n + 1),
        (n * highFixedScoreDenominator C.densityLower cMass * (2 / k) ^ d) ^ r /
          r.factorial * ∫ u, H r u
            ∂Measure.pi fun _ => volume.restrict (spatialPatchBox d) := by
      let _ := cubeVolume_isProbability d
      have hR r y' :=
        highMarkedSampleNumerator_measurable r π activation hAct a V η p hp pReset hpReset
          cReset hcReset g w hg hw φ hφ c y'
      have hRaw r : Integrable (selectedRawSquareEnergy (highMarkedSampleNumerator r π activation a V η p pReset cReset g w φ c))
        (Measure.pi fun _ => (cubeVolume d).restrict (highTorusPatch d k j)) ∧
      ∫ x', selectedRawSquareEnergy (highMarkedSampleNumerator r π activation a V η p pReset cReset g w φ c) x'
        ∂Measure.pi (fun _ => (cubeVolume d).restrict (highTorusPatch d k j)) ≤
        ((2 / k) ^ d) ^ r *
          ∫ u, (H r) u ∂Measure.pi fun _ => volume.restrict (spatialPatchBox d) := by
        have hH := (hH r)
        let _ := cubeVolume_isProbability d
        have hrawMeas : Measurable (selectedRawSquareEnergy (highMarkedSampleNumerator r π activation a V η p pReset cReset g w φ c)) :=
          Finset.measurable_sum _ (by fun_prop)
        have hraw0 x' : 0 ≤ selectedRawSquareEnergy (highMarkedSampleNumerator r π activation a V η p pReset cReset g w φ c) x' :=
          Finset.sum_nonneg fun y' _ => sq_nonneg _
        have heval := ((hH.smul_measure ENNReal.ofReal_ne_top).mono_measure (highPatchProductChart_map_le hk j)).comp_measurable (highPatchProductChart_measurable d k j)
        have hmem : ∀ᵐ x' ∂Measure.pi fun _ : Fin r => (cubeVolume d).restrict _,
            ∀ i, x' i ∈ highTorusPatch d k j :=
          ae_all_iff.mpr fun i => Measure.tendsto_eval_ae_ae.eventually
            (ae_restrict_mem (highTorusPatch_measurableSet d k j))
        have hrawI := by
          apply heval.mono' hrawMeas.aestronglyMeasurable
          filter_upwards [hmem] with x' hx
          rw [Real.norm_eq_abs, abs_of_nonneg (hraw0 x')]
          grind
        use hrawI
        exact (integral_mono_ae hrawI heval (hmem.mono (by grind))).trans (by
            simpa using (by
              have hs := hH.smul_measure (c := ENNReal.ofReal (((2/k)^d)^Fintype.card (Fin r)))
                ENNReal.ofReal_ne_top
              rw [← integral_map (highPatchProductChart_measurable d k j).aemeasurable (hs.mono_measure (highPatchProductChart_map_le hk j)).aestronglyMeasurable]
              exact (integral_mono_measure (highPatchProductChart_map_le hk j)
                    (Filter.Eventually.of_forall (hH0 r)) hs).trans_eq (by rw [integral_smul_measure, ENNReal.toReal_ofReal (by positivity), smul_eq_mul]) : ∫ x', (H r) (highPatchProductChart d k j x')
              ∂Measure.pi (fun _ => (cubeVolume d).restrict (highTorusPatch d k j)) ≤
            ((2/k)^d)^Fintype.card (Fin r) *
              ∫ u, (H r) u ∂Measure.pi fun _ => volume.restrict (spatialPatchBox d)))
      have hs := high_marked_design_raw_factorial_series _ n
        _ (highTorusPatch_measurableSet d k j)
        _ C.densityLower cMass C.densityLower_pos hcMass (highRawDensityMass_mem_Icc p hp C.densityLower C.densityUpper C.densityLower_pos (Filter.Eventually.of_forall hraw)).1 π activation a V η ha p hp
        pReset cReset g w φ c
        (highMarkedResponseMass_measurable a V η g w hg hw φ hφ c)
        (high_normalized_design_probability p hp C.densityLower C.densityUpper C.densityLower_pos
        (Filter.Eventually.of_forall hraw)) (by grind) hq hwo hro hR fun r => (hRaw r).1
      refine ⟨hs.1, hs.2.trans ?_⟩
      apply Finset.sum_le_sum
      intro r hr
      calc
        _ ≤ (n * highFixedScoreDenominator C.densityLower cMass) ^ r / r.factorial *
            (((2 / k) ^ d) ^ r * ∫ u, H r u
              ∂Measure.pi fun _ => volume.restrict (spatialPatchBox d)) :=
          mul_le_mul_of_nonneg_left (by grind) (by
        apply div_nonneg
        · exact pow_nonneg (mul_nonneg (Nat.cast_nonneg n)
            (high_fixed_score_denominator_pos C.densityLower_pos hcMass).le) r
        simp)
        _ = _ := by ring
    have hlocal j := high_marked_original_design_spatial_series j
      _ _ (hAct j)
      _ (hReset j) _ (hcReset j)
      _ _
      (highLocalFieldWithout_continuous d k D η c j).measurable
      (highPeriodicTensor_contDiff d k j).continuous.measurable
      _ (highLocalFrameFeature_measurable k j) _
      (hqLocal j) fun x' hx => by
        by_contra h
        exact hx (highPeriodicTensor_supported_patch d k j h)
      (hOutside j) _ (hH j) (hH0 j) (hdom j)
    have hSm : Measurable (highFrameFullMarkedScore d k D n π activation a V η p pReset cReset c) := by
      apply measurable_from_prod_countable_left
      intro y'
      apply Finset.measurable_sum
      intro j hj
      let g := highLocalFieldWithout d k D η c j
      let w := highPeriodicTensor d k j
      let φ : Covariate d → HighFrameIndex d D → ℝ := fun x' => highLocalFrameFeature k j x'
      have hg : Measurable g := (highLocalFieldWithout_continuous d k D η c j).measurable
      have hw : Measurable w := (highPeriodicTensor_contDiff d k j).continuous.measurable
      have hφ : ∀ γ, Measurable fun x' => φ x' γ := highLocalFrameFeature_measurable k j
      have hR := highMarkedSampleNumerator_measurable n (π j) _ (hAct j)
        a V η p hp _ (hReset j) _ (hcReset j) g w hg hw φ hφ (c j) y'
      have hL : Measurable fun x' => selectedRawLikelihood p
          _ x' y' :=
        (Finset.measurable_prod _ (by fun_prop)).mul (Finset.measurable_prod _ fun i _ =>
          (highMarkedResponseMass_measurable a V η g w hg hw φ hφ (c j) (y' i)).comp (measurable_pi_apply i))
      change Measurable fun x' =>
        highMarkedLocalScore _ _ a V η (p ∘ x') (fun e => pReset j e ∘ x')
          _ (g ∘ x') (w ∘ x') (φ ∘ x') _ y'
      simp_rw [high_marked_sample_score_eq_ratio]
      fun_prop
    have hEm : Measurable Eglobal := by
      apply Finset.measurable_sum
      intro y' hy
      exact (Finset.measurable_prod _ fun i _ =>
        ternaryMass_measurable_comp a V _ (by fun_prop) _).mul
          (by fun_prop)
    have hEn x' : 0 ≤ Eglobal x' :=
      Finset.sum_nonneg fun y' _ => mul_nonneg
        (Finset.prod_nonneg (by grind)) (sq_nonneg _)
    have hpoint x' := by
      have he := highFrameMarkedScore_energy_bound d k D n hk π activation hActI a V η C.densityUpper ha (by linarith [C.one_lt_densityUpper])
        (p ∘ x') (fun j e => pReset j e ∘ x')
        (by fun_prop)
        (by grind) cReset hcReset c x'
        (fun i => (C.densityLower_pos.trans_le (hraw _).1).ne')
        (fun i y' => hcMass.trans_le (hq _ y'))
        (fun j e i y' => hqReset j e _ y') fun j => hDensity j x'
      rw [ternary_index_product_integral] at he
      have hloc j :
          ∫ y', highFrameMarkedScore d k D n π activation a V η (p ∘ x')
            (fun j e => pReset j e ∘ x') cReset c x' j y' ^ 2
            ∂Measure.pi (fun i => ternaryIndexMeasure a (F _) V ha
              fun y' => (hcMass.trans_le (hq (x' i) y')).le) = Elocal j x' := by
        have hreg := highFrameField_coefficientRegression d k D n hk η c j x'
        change coefficientRegression η (highLocalFieldWithout d k D η c j ∘ x')
          (highPeriodicTensor d k j ∘ x') ((highLocalFrameFeature k j) ∘ x') _ =
            fun i => F _ at hreg
        have hs := high_marked_sample_energy_integral n (π j) (activation j) a V η ha p (pReset j)
          (cReset j) _ _
            _ _ x'
              fun x' y' => hcMass.trans_le (hqLocal j x' y')
        rw [ternary_index_product_integral, hreg] at hs
        rwa [ternary_index_product_integral]
      unfold F at hloc
      simp_rw [hloc] at he
      exact he
    have hu : Integrable (fun x' => (3 ^ d : ℕ) * ∑ j, Elocal j x') μ :=
      (integrable_finsetSum _ fun j _ => (hlocal j).1).const_mul _
    have hEI := by
      apply hu.mono' hEm.aestronglyMeasurable
      exact Filter.Eventually.of_forall fun x' => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hEn x')]
        exact hpoint x'
    have hs := response_sample_square_integrable_integral n μ a V ha F hF
      (fun x' y' => hcMass.le.trans (hq x' y')) S hSm hEI
    use hs.1
    rw [hs.2]
    calc
      _ ≤ _ := integral_mono hEI hu hpoint
      _ = _ := by
        rw [integral_const_mul, integral_finsetSum _ fun j _ => (hlocal j).1]
      _ ≤ _ := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => (hlocal j).2) (Nat.cast_nonneg _)
  have hs := high_frame_complete_design_spatial_series
    (fun _ => π) (fun _ => act) (by fun_prop) (by fun_prop)
      _ hp.of_uncurry_left
    (highUnionSourceDensity_coarse_interval C R G h)
    _
    (fun j => highUnionSourceResetDensity_measurable C R G j h)
    (fun j => highUnionSourceResetDensity_abs_le C R G j h)
    (fun j => highUnionSourceResetDensity_outside C R j h)
    _
    (fun j => highUnionSourceResetCoefficient_measurable C R G j h)
     (by grind) (fun j x => hDensity j h x) hdom
  have he : highSampleIndexKernel n a V p F hp hF h =
      (Measure.pi fun _ => highNormalizedDesignLaw (p h)).compProd
        (responseSampleIndexKernel n a V Fh (highFrameField_contDiff d k η _).continuous.measurable) := by
    rw [highSampleIndexKernel_apply]
    have hed := (highSample_index_density n _ _ hp.of_uncurry_left hF.of_uncurry_left a V (high_normalized_design_probability _ hp.of_uncurry_left
      C.densityLower C.densityUpper C.densityLower_pos
      (Filter.Eventually.of_forall (highUnionSourceDensity_coarse_interval C R G h)))
      (fun x => C.densityLower_pos.le.trans (highUnionSourceDensity_coarse_interval C R G h x).1)
      (C.densityLower_pos.trans_le
      (highRawDensityMass_mem_Icc _ hp.of_uncurry_left
        C.densityLower C.densityUpper C.densityLower_pos
        (Filter.Eventually.of_forall (highUnionSourceDensity_coarse_interval C R G h))).1) fun x y => hcMass.le.trans (hq h x y)).symm
    grind [highSampleReference, highNormalizedDesignLaw]
  have hS : highHistoryLikelihoodScore _
      (fun {_ _} h => highNeighborLabels_symmetric d k _ _ h) π act n a V η p F h =
      highFrameFullMarkedScore d k D n (fun _ => π) (fun _ => act) a V η (p h)
        (fun j => highUnionSourceResetDensity C R j h)
        (fun j => highUnionSourceResetCoefficient C R j h) c := by
    funext z
    exact highUnionSourceLikelihoodScore_eq_sum C R n hk a V η h z.1 z.2
  dsimp
  rwa [hS,he]
end

section
attribute [local irreducible] highUnionSourceDensity highUnionSourceState historyMarkedAppend

end

section
attribute [local irreducible] highUnionSourceDensity highUnionSourceState historyMarkedAppend
theorem completeSource_original_all_geometry [NeZero d]
    (C) (Q : LowSmoothnessTernaryConstants C) :
    ∃ Cfr0 eta0, 1 ≤ Cfr0 ∧ 0 < eta0 ∧
      ∀ k D M q : ℕ, ∀ (_ : NeZero k), ∀ (_ : LinearOrder (HighWindowLabels d k)),
      4 ≤ k → 3 ≤ D → 2 ≤ q → highCenterResolutionThreshold C ≤ M →
      ∀ Cfr c0 ell N mu cf, Cfr0 ≤ Cfr → 1 ≤ ell → ell < N → 0 ≤ cf →
      cf*(k : ℝ)^(-C.smoothness) ≤ eta0 →
      shrunkDensityExponent C.densityLower C.densityUpper M ≤ c0 →
      (∀ j : Fin (D-2), 0 < higherBandTargetScale d (j.val+3) N mu) →
      (∀ j : Fin (D-2), ell < higherBandTargetScale d (j.val+3) N mu → j.val+3 ≤ M) →
      ∀ Rbound, (∀ r ∈ ordinaryFineAliasTargetSet d D ell N mu, 1 ≤ r ∧ r ≤ Rbound) →
      ∀ V, |V-Q.v| ≤ Q.ρ → ∀ j,
      ∀ h,
      ∀ n, ∀ x, (∀ i, x i ∈ highTorusPatch d k j) →
      let R := completeSourceRows C k D M q Cfr (spatialInterpolationLambda d) ell N mu
      let eta := cf*k^(-C.smoothness)
      let Chi := highSeparatedScoreExponentialConstant Q.a Q.ρ C.densityUpper 1 1
      selectedRawSquareEnergy (highUnionSourceRawNumerator C R n Q.a V eta h j) x ≤
        completeSourceGeometryEnvelope D M Rbound q C.densityLower C.densityUpper c0 ell N mu Cfr Q.a Q.ρ eta
          Chi (highRowTotalMass R.rowMass) n (highPatchProductChart d k j x) := by
  obtain ⟨CG,eG,hCG,heG,hguards⟩ := completeSource_original_local_guards C Q
  obtain ⟨CR,eR,hCR,heR,hresponse⟩ := completeSource_original_response_exact_and_low_counts C Q
  obtain ⟨CP,eP,hCP,heP,hpair⟩ := (by
    obtain ⟨Cfr0,eta0,hfr0,heta0,hresponse⟩ := completeSource_original_response_exact_and_low_counts C Q
    use Cfr0,eta0,hfr0,heta0
    intro k D M q hk0 horder hk hD hq hM Cfr lam ell N mu cf hfr hell hellN hcf heta V hV j h x hx y
    let R := completeSourceRows C k D M q Cfr lam ell N mu
    let eta := cf*k^(-C.smoothness)
    let c := (highUnionSourceState C R h).2
    let U := fun i => highLocalCoordinates d k j (x i)
    have ha := high_source_interval_numeric C _ hM
    have hp i :=
      highUnionSourceDensity_interval C R (completeSourceRows_guards C k D M q hD (by omega) hM Cfr lam ell N mu
      (hfr0.trans hfr) hell hellN) h (x i)
    have hU i r : |U i r| ≤ 2 :=
      (highLocalCoordinates_abs_le_one d k j _ r).trans (by norm_num)
    have hQ i :=
      highLocalCoordinates_abs_le_one d k j (x i)
    have completeSourceRawNumerator_count_two (ad bd) (ha : 0 < ad) (hab : ad < bd) (p g w) (hp : ∀ i, p i ∈ Icc ad bd) (c) : completeSourceRawNumerator ad bd lam ell N mu D M q Cfr Q.a V eta U p g w c y =
      eta^2 * w 0 * w 1 * p 0 * p 1 *
        ((1 + N * exactEuclideanDistance (U 0) (U 1)) *
          Real.exp (-(N * exactEuclideanDistance (U 0) (U 1)))) *
        ternaryMeanDerivative Q.a (coefficientRegression eta g w (fun i => highFrameFeature (U i)) c 0) (y 0) *
        ternaryMeanDerivative Q.a (coefficientRegression eta g w (fun i => highFrameFeature (U i)) c 1) (y 1) := by
      unfold completeSourceRawNumerator
      rw [completeSourceSignedFirstAction_eq_family,
        singletonFirstAction_zero_other_count ad bd ha hab D q (by omega) (by omega) (by omega)
          Cfr p hp c,
        higherBandFamilyFirstAction_zero_small_count ad bd lam ell N mu ha hab D M q (by omega)
          (by omega) (by omega) Cfr U hU p hp c]
      simp only [add_zero, Fin.prod_univ_two]
      exact finePairThreeRow_count_two_numerator hD ad bd ell N ha hab hell.le hellN.le D M q
        (by omega) ((by exact_mod_cast (highCenterResolution_guards C _ hM).1)) hq Cfr Q.a V eta (by linarith) U hQ p hp g w c y
    exact ((hresponse k D M q hk0 horder hk hD (by omega) hM Cfr lam ell N mu cf
      hfr hell hellN hcf heta V hV j h 2 x hx y).1).trans (completeSourceRawNumerator_count_two _ _ ha.1 ha.2
                    (fun i => highUnionSourceDensity C R h (x i)) (fun i => highLocalFieldWithout d k D eta c j (x i)) (fun i => highPeriodicTensor d k j (x i)) hp _) : ∃ Cfr0 eta0, 1 ≤ Cfr0 ∧ 0 < eta0 ∧
    ∀ k D M q : ℕ, ∀ (_ : NeZero k), ∀ (_ : LinearOrder (HighWindowLabels d k)),
    4 ≤ k → 3 ≤ D → 2 ≤ q → highCenterResolutionThreshold C ≤ M →
    ∀ Cfr lam ell N mu cf, Cfr0 ≤ Cfr → 0 < ell → ell < N → 0 ≤ cf →
    cf*(k : ℝ)^(-C.smoothness) ≤ eta0 →
    ∀ V, |V-Q.v| ≤ Q.ρ → ∀ j,
    ∀ h,
    ∀ x, (∀ i, x i ∈ highTorusPatch d k j) →
    ∀ y,
    let R := completeSourceRows C k D M q Cfr lam ell N mu
    let eta := cf*k^(-C.smoothness)
    let c := (highUnionSourceState C R h).2
    let U := fun i => highLocalCoordinates d k j (x i)
    let g := fun i => highLocalFieldWithout d k D eta c j (x i)
    let w := fun i => highPeriodicTensor d k j (x i)
    highUnionSourceMarkedNumerator C R 2 Q.a V eta j h x y =
      eta^2*w 0*w 1*highUnionSourceDensity C R h (x 0)*highUnionSourceDensity C R h (x 1)*
      ((1+N*exactEuclideanDistance (U 0) (U 1))*Real.exp (-(N*exactEuclideanDistance (U 0) (U 1))))*
      ternaryMeanDerivative Q.a (coefficientRegression eta g w (fun i => highFrameFeature (U i)) (c j) 0) (y 0)*
      ternaryMeanDerivative Q.a (coefficientRegression eta g w (fun i => highFrameFeature (U i)) (c j) 1) (y 1))
  obtain ⟨CH,eH,hCH,heH,hhigher⟩ := (by
    obtain ⟨CfrG,etaG,hfrG,hetaG,hguards⟩ := completeSource_original_local_guards C Q
    obtain ⟨CfrR,etaR,hfrR,hetaR,hresponse⟩ := completeSource_original_response_exact_and_low_counts C Q
    use max CfrG CfrR, min etaG etaR, by grind, lt_min hetaG hetaR
    intro k D M q hk0 horder hk hD hq hM Cfr c0 ell N mu cf hfr hell hellN hcf heta htau hnu hFine
      Rbound hI V hV j h n hn hnD x hx
    let lam := spatialInterpolationLambda d
    let R := completeSourceRows C k D M q Cfr lam ell N mu
    let eta := cf*k^(-C.smoothness)
    let c := (highUnionSourceState C R h).2
    let U := highPatchProductChart d k j x
    let p := fun i => highUnionSourceDensity C R h (x i)
    let g := fun i => highLocalFieldWithout d k D eta c j (x i)
    let w := fun i => highPeriodicTensor d k j (x i)
    have hfrg := (le_max_left CfrG CfrR).trans hfr
    have hfr1 := hfrG.trans hfrg
    have hellp : 0 < ell := lt_of_lt_of_le zero_lt_one hell
    have H := hguards k D M q hk0 horder hk hD hq hM Cfr lam ell N mu cf hfrg hellp hellN hcf (heta.trans (min_le_left _ _)) h
    have had := high_source_interval_numeric C _ hM
    have hUi i l : |U i l| ≤ 2 :=
      (highLocalCoordinates_abs_le_one d k j _ l).trans (by norm_num)
    have hpi i : p i ∈ Icc _ _ :=
      highUnionSourceDensity_interval C R (completeSourceRows_guards C k D M q hD hq hM Cfr lam ell N mu hfr1 hellp hellN) h _
    have hp f hf u : 0 ≤ ternaryMass Q.a f V u :=
      Q.c_pos.le.trans ((Q.legal f V hf hV).2.2.1 u)
    have hcap := completeSourceRawNumerator_higher_square_le_geometry C.densityLower C.densityUpper c0 ell N mu
      C.densityLower_pos hell D M Rbound q (by grind) htau hn hnD hq hnu hFine hI Cfr Q.a V eta Q.ρ
      hfr1 Q.a_pos H.amplitude_nonneg Q.ρ_pos.le H.amplitude_half U hUi p g w (by grind)
      (fun i => H.without_abs j (x i)) (fun i => H.weight_abs j (x i)) (c j) (H.coefficient_ball j) hp
    have he y : highUnionSourceRawNumerator C R n Q.a V eta h j x y =
        completeSourceRawNumerator _ _ lam ell N mu
          D M q Cfr Q.a V eta U p g w (c j) y :=
      (hresponse k D M q hk0 horder hk hD hq hM Cfr lam ell N mu cf ((le_max_right CfrG CfrR).trans hfr) hellp hellN hcf (heta.trans (min_le_right _ _))
        V hV j h n x hx y).1
    have hs : selectedRawSquareEnergy (highUnionSourceRawNumerator C R n Q.a V eta h j) x =
        ∑ y : Fin n → Fin 3, completeSourceRawNumerator (C.densityLower+1/(M : ℝ)) (C.densityUpper-1/(M : ℝ)) lam ell N mu D M q Cfr Q.a V eta U p g w (c j) y^2 := by
      apply Finset.sum_congr (by ext y; simp)
      grind
    grind [selectedRawSquareEnergy] : ∃ Cfr0 eta0, 1 ≤ Cfr0 ∧ 0 < eta0 ∧
    ∀ k D M q : ℕ, ∀ (_ : NeZero k), ∀ (_ : LinearOrder (HighWindowLabels d k)),
    4 ≤ k → 3 ≤ D → 1 ≤ q → highCenterResolutionThreshold C ≤ M →
    ∀ Cfr c0 ell N mu cf, Cfr0 ≤ Cfr → 1 ≤ ell → ell < N → 0 ≤ cf →
    cf*(k : ℝ)^(-C.smoothness) ≤ eta0 →
    shrunkDensityExponent C.densityLower C.densityUpper M ≤ c0 →
    (∀ j : Fin (D-2), 0 < higherBandTargetScale d (j.val+3) N mu) →
    (∀ j : Fin (D-2), ell < higherBandTargetScale d (j.val+3) N mu → j.val+3 ≤ M) →
    ∀ Rbound, (∀ r ∈ ordinaryFineAliasTargetSet d D ell N mu, 1 ≤ r ∧ r ≤ Rbound) →
    ∀ V, |V-Q.v| ≤ Q.ρ → ∀ j,
    ∀ h,
    ∀ n, 3 ≤ n → n ≤ D → ∀ x,
    (∀ i, x i ∈ highTorusPatch d k j) →
    let R := completeSourceRows C k D M q Cfr (spatialInterpolationLambda d) ell N mu
    let eta := cf*k^(-C.smoothness)
    selectedRawSquareEnergy (highUnionSourceRawNumerator C R n Q.a V eta h j) x ≤
      completeSourceHigherGeometryEnvelope (D := D) C.densityLower C.densityUpper c0 ell N mu
        M Rbound q Cfr Q.a Q.ρ eta (highPatchProductChart d k j x))
  obtain ⟨CB,eB,hCB,heB,hcrude⟩ := completeSourceNumerator_original_field_bound C Q
  let C0 := max (max CG CR) (max CP (max CH CB))
  let e0 := min (min eG eR) (min eP (min eH eB))
  have hG0 : CG ≤ C0 := (le_max_left _ _).trans (le_max_left _ _)
  have hR0 : CR ≤ C0 := (le_max_right _ _).trans (le_max_left _ _)
  have hP0 : CP ≤ C0 := (le_max_left _ _).trans (le_max_right _ _)
  have heR0 : e0 ≤ eR := (min_le_left _ _).trans (by simp)
  have heP0 : e0 ≤ eP := (min_le_right _ _).trans (by simp)
  use C0,e0,hCG.trans hG0,by positivity
  intro k D M q hk0 horder hk hD hq hM Cfr c0 ell N mu cf hfr hell hellN hcf heta htau hnu hFine
    Rbound hI V hV j h n x hx
  let lam := spatialInterpolationLambda d
  let R := completeSourceRows C k D M q Cfr lam ell N mu
  let eta := cf*k^(-C.smoothness)
  let c := (highUnionSourceState C R h).2
  let U := highPatchProductChart d k j x
  let p := fun i => highUnionSourceDensity C R h (x i)
  let g := fun i => highLocalFieldWithout d k D eta c j (x i)
  let w := fun i => highPeriodicTensor d k j (x i)
  let Chi := highSeparatedScoreExponentialConstant Q.a Q.ρ C.densityUpper 1 1
  have hellp := lt_of_lt_of_le zero_lt_one hell
  have H := hguards k D M q hk0 horder hk hD (by omega) hM Cfr lam ell N mu cf
    (hG0.trans hfr) hellp hellN hcf (heta.trans ((min_le_left _ _).trans (by simp))) h
  have G := completeSourceRows_guards C k D M q hD (by omega) hM Cfr lam ell N mu (hCG.trans (hG0.trans hfr)) hellp hellN
  rcases n with _|_|_|n
  · have hz y := (hresponse k D M q hk0 horder hk hD (by omega) hM Cfr lam ell N mu cf
      (hR0.trans hfr) hellp hellN hcf (heta.trans heR0) V hV j h 0 x hx y).2 (by omega)
    apply le_of_eq
    apply Finset.sum_eq_zero
    intro y _
    change highUnionSourceMarkedNumerator C R 0 Q.a V eta j h x y^2 = 0
    grind
  · have hz y := (hresponse k D M q hk0 horder hk hD (by omega) hM Cfr lam ell N mu cf
      (hR0.trans hfr) hellp hellN hcf (heta.trans heR0) V hV j h 1 x hx y).2 (by omega)
    apply le_of_eq
    apply Finset.sum_eq_zero
    intro y _
    change highUnionSourceMarkedNumerator C R 1 Q.a V eta j h x y^2 = 0
    grind
  · obtain ⟨had,hab⟩ := high_source_interval_numeric C _ hM
    have hM2 := by exact_mod_cast (highCenterResolution_guards C _ hM).1
    have hpi i :=
      highUnionSourceDensity_interval C R G h (x i)
    have hUi i := highLocalCoordinates_abs_le_one d k j (x i)
    have hf i :=
      H.regression_abs j _ (H.coefficient_ball j) (x i)
    have he y : highUnionSourceRawNumerator C R 2 Q.a V eta h j x y =
        finePairCountTwoRawNumerator (C.densityLower+1/M) (C.densityUpper-1/M) ell N D M q
          Cfr Q.a V eta U p g w (c j) y := by
      exact (hpair k D M q hk0 horder hk hD hq hM Cfr lam ell N mu cf
        (hP0.trans hfr) hellp hellN hcf (heta.trans heP0) V hV j h x hx y).trans (finePairThreeRow_count_two_numerator hD _ _ ell N had hab hellp.le hellN.le
        D M q (by omega) hM2 hq Cfr Q.a V eta (by linarith) U hUi p hpi g w (c j) y).symm
    change selectedRawSquareEnergy _ x ≤
      finePairCountTwoGeometryEnvelope _ Q.a Q.ρ eta N U
    have hs : selectedRawSquareEnergy (highUnionSourceRawNumerator C R 2 Q.a V eta h j) x =
        ∑ y : Fin 2 → Fin 3, finePairCountTwoRawNumerator (C.densityLower+1/(M : ℝ))
          (C.densityUpper-1/(M : ℝ)) ell N D M q Cfr Q.a V eta U p g w (c j) y^2 := by
      unfold selectedRawSquareEnergy
      congr! 2 with y
      rw [he]
    exact hs.trans_le (by simpa using (finePairCountTwoRawNumerator_sum_square_le_geometry hD _ _ ell N had hab hellp.le hellN.le
      D M q (by omega) hM2 hq Cfr Q.a V eta Q.ρ (by linarith) Q.a_pos Q.ρ_pos.le U hUi
      p g w hpi (fun i => H.weight_abs j _) _ hf))
  · by_cases hnD : n+3 ≤ D
    · change selectedRawSquareEnergy _ x ≤
        if n+3 ≤ D then completeSourceHigherGeometryEnvelope C.densityLower C.densityUpper c0 ell N mu
          M Rbound q Cfr Q.a Q.ρ eta U else (3*Chi^2)^(n+3)*eta^4*(highRowTotalMass R.rowMass+1)^2
      exact if_pos hnD ▸ hhigher k D M q hk0 horder hk hD (by omega) hM Cfr c0 ell N mu cf
        ((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hfr) hell hellN hcf (heta.trans ((min_le_right _ _).trans (by simp))) htau hnu hFine Rbound hI V hV j h _ (by omega) hnD x hx
    · change selectedRawSquareEnergy _ x ≤
        if n+3 ≤ D then completeSourceHigherGeometryEnvelope C.densityLower C.densityUpper c0 ell N mu
          M Rbound q Cfr Q.a Q.ρ eta U else (3*Chi^2)^(n+3)*eta^4*(highRowTotalMass R.rowMass+1)^2
      rw [if_neg hnD]
      apply crude_raw_square_energy_pointwise Chi eta _
      · exact ((by simp [highSeparatedScoreExponentialConstant] : 0 < highSeparatedScoreExponentialConstant Q.a Q.ρ C.densityUpper 1 1)).le
      · exact G.total_positive.le
      · exact hcrude k D M q _ hk0 horder hk hD (by omega) (by omega) hM Cfr lam ell N mu cf
          ((((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hfr) hellp hellN hcf (heta.trans ((min_le_right _ _).trans (by simp))) V hV j h
end

section
variable {d k D M q : ℕ} [NeZero d] [NeZero k] [LinearOrder (HighWindowLabels d k)]
    (C : ModelConstants d) (hD : 3 ≤ D) (hq : 1 ≤ q)
    (hM : highCenterResolutionThreshold C ≤ (M : ℝ))
    (Cfr lam ℓ N μ : ℝ) (hCfr : 1 ≤ Cfr) (hℓ : 0 < ℓ) (hℓN : ℓ < N)
include hD hq hM hCfr hℓ hℓN

theorem completeSourceRows_mass_positive (i) :
    0 < (completeSourceRows C k D M q Cfr lam ℓ N μ).rowMass i := by
  have ha := high_source_interval_numeric C _ hM
  exact sourceRowMass_positive_actual d k D M q hD hq _ _ ha.1 ha.2 Cfr
    (by linarith) lam ℓ N μ hℓ hℓN i

/-- Probability of the actual full source path follows from its primitive
finite packet guards and the explicit history positivity budget. -/
theorem completeSourcePrior_probability (T) (hT : 0 ≤ T)
    (hsmall : T * (highRowTotalMass (completeSourceRows C k D M q Cfr lam ℓ N μ).rowMass /
      highCenterMix C) / historyReferenceRho (3^d) ≤ 1 / (2+8*(3^d : ℕ)^2))
    (t) (ht : t ∈ Icc 0 T) :
    IsProbabilityMeasure (historyMarkedPrior (fun i j => j ∈ highNeighborLabels d k i) (3^d) t
      (highUnionLaw (completeSourceRows C k D M q Cfr lam ℓ N μ) (highCenterMix C))
      (highUnionActivation (completeSourceRows C k D M q Cfr lam ℓ N μ) (highCenterMix C))) :=
  highUnionSourcePrior_probability C _
    (completeSourceRows_guards C k D M q hD hq hM Cfr lam ℓ N μ hCfr hℓ hℓN)
    (by grind [completeSourceRows_mass_positive]) T hT hsmall t ht

/-- Actual canonical append cancellation closes mass-law invariance for
all retained rows, including every higher coarse/fine target. -/
theorem completeSourceMass_prior_law (T) (hT : 0 ≤ T)
    (hsmall : T * (highRowTotalMass (completeSourceRows C k D M q Cfr lam ℓ N μ).rowMass /
      highCenterMix C) / historyReferenceRho (3^d) ≤ 1 / (2+8*(3^d : ℕ)^2))
    (t) (ht : t ∈ Icc 0 T) :
    Measure.map (highUnionSourceMass C (completeSourceRows C k D M q Cfr lam ℓ N μ))
      (historyMarkedPrior _ (3^d) t
        (highUnionLaw (completeSourceRows C k D M q Cfr lam ℓ N μ) (highCenterMix C))
        (highUnionActivation (completeSourceRows C k D M q Cfr lam ℓ N μ) (highCenterMix C))) =
    Measure.map (highUnionSourceMass C (completeSourceRows C k D M q Cfr lam ℓ N μ))
      (historyMarkedReference _ (3^d)
        (highUnionLaw (completeSourceRows C k D M q Cfr lam ℓ N μ) (highCenterMix C))) :=
  highUnionSourceMass_prior_law_of_append_annihilation C _
    (completeSourceRows_guards C k D M q hD hq hM Cfr lam ℓ N μ hCfr hℓ hℓN)
    (by grind [completeSourceRows_mass_positive])
    T hT hsmall
    (completeSourceMass_append_indicator_zero C hD hq hM Cfr lam ℓ N μ hCfr hℓ hℓN) t ht
end

section Generic
variable {d k F : ℕ} {I : Type*} [Fintype I] {E : I → Type*}
    [∀ i, MeasurableSpace (E i)] [∀ i, StandardBorelSpace (E i)]
    [NeZero k] [LinearOrder (HighWindowLabels d k)]
    (C : ModelConstants d) (R : HighUnionRowData d k F I E)
    {M Cfr : ℝ} (G : HighUnionSourceGuards C M Cfr R)
include G

/-- Actual complete-union reference fiber means and true torus block
oscillation yield the mass-tilted exceptional probability. -/
theorem highUnionSourceMass_reference_tilted_tail (hk : 2 ≤ k) (n : ℕ) (ε)
    (hε : 8*highHistoryMassParameter d k C.densityLower C.densityUpper*n ≤ ε) :
    (massPowerTilt
      (historyMarkedReference _ (3^d)
        (highUnionLaw R (highCenterMix C))) (highUnionSourceMass C R) n).real
      {h | ε < |highUnionSourceMass C R h-1|} ≤
      2*Real.exp (-ε^2/(8*highHistoryMassParameter d k C.densityLower C.densityUpper)) := by
  letI := highUnionSourceLaw_probability C R G
  letI := historyMarkedReference_probability _ (highNeighborLabels_self_mem d k)
    (fun {_ _} h => highNeighborLabels_symmetric d k _ _ h) _
    (by grind) (highNeighbor_dependency_card d k)
    (highUnionLaw R (highCenterMix C))
  have highUnionSourceMass_coarse_interval (h) : highUnionSourceMass C R h ∈ Icc C.densityLower C.densityUpper := by
    have hg := highCenterResolution_guards C M G.resolution
    have hM0 : 0 < M := by linarith
    have hb := highUnionSourceMass_interval C R G h
    exact ⟨(le_add_of_nonneg_right (by positivity)).trans hb.1, hb.2.trans (sub_le_self _ (by positivity))⟩
  exact massPowerTilt_abs_tail _ _ (highUnionSourceMass_measurable C R G) n
    C.densityLower C.densityUpper C.densityLower_pos (highUnionSourceMass_coarse_interval)
    (highUnionSourceMass_reference_mean_one C R G) _ ε
    (highHistoryMassParameter_pos d k _ _ (by omega)
      (C.densityLower_lt_one.trans C.one_lt_densityUpper))
    (highUnionSourceMass_reference_mgf C R G hk) hε

end Generic

section ActualFinePair
variable {d k D M q : ℕ} [NeZero d] [NeZero k] [LinearOrder (HighWindowLabels d k)]
    (C : ModelConstants d) (Cfr T₀ N : ℝ)
    (hD : 3 ≤ D) (hq : 1 ≤ q) (hM : highCenterResolutionThreshold C ≤ (M : ℝ))
    (hCfr : 1 ≤ Cfr) (hT₀ : 0 < T₀) (hTN : T₀ < N)
include hD hq hM hCfr hT₀ hTN

end ActualFinePair

end

/-- The actual fixed geometric mass-MGF constant. -/
def highHistoryMassMomentConstant (d) (a b : ℝ) :=
  2^(2*d) * (b-a)^2 / 8

theorem highHistoryMassMomentConstant_pos (d a b) (hab : a < b) :
    0 < highHistoryMassMomentConstant d a b := by
  unfold highHistoryMassMomentConstant
  positivity

/-- Actual rounded saddle parameters satisfy the true mass-tail epsilon guard eventually. -/
theorem eventually_highHistoryMass_saddle_guard {d : ℕ} (hd : 0 < d)
     (hm : 0 < m) (hθ : 0 < θ) (hcm : 0 < cm) (C a b) (hab : a < b) :
    ∀ᶠ x : ℝ in atTop, 2 ≤ lowerSaddleGrid d m θ C x ∧
      8 * highHistoryMassParameter d (lowerSaddleGrid d m θ C x) a b * x ≤ cm / lowerSaddleM m x := by
  have hdR : (0 : ℝ) < d := by positivity
  filter_upwards [eventually_lowerSaddle_grid_and_mass hdR hm hθ hcm (highHistoryMassMomentConstant_pos d a b hab) C 2] with x hx
  use hx.1
  rw [(by
    have highHistoryMassParameter_eq_hpower (k) (hk : 0 < k) : highHistoryMassParameter d k a b = highHistoryMassMomentConstant d a b * (k : ℝ)⁻¹^d := by
      rw [(by
        unfold highHistoryMassParameter
        rw [div_pow, Nat.mul_comm 2 d, pow_mul]
        field_simp : highHistoryMassParameter d k a b = 2^(2*d) * (b-a)^2 / (8 * k^d))]
      unfold highHistoryMassMomentConstant
      ring
    rw [highHistoryMassParameter_eq_hpower _
      (by exact_mod_cast lowerSaddleGrid_positive _ m θ C x)]
    simp [lowerSaddleH] : highHistoryMassParameter d (lowerSaddleGrid d m θ C x) a b =
    highHistoryMassMomentConstant d a b * lowerSaddleH d m θ C x^(d : ℝ))]
  unfold lowerSaddleMu at hx
  linarith

section
attribute [local instance] Classical.propDecidable
section Pointwise
variable {d k D M q : ℕ} [NeZero d] [NeZero k] [LinearOrder (HighWindowLabels d k)]
    (C : ModelConstants d) (hD : 3 ≤ D) (hq : 1 ≤ q)
    (hM : highCenterResolutionThreshold C ≤ (M : ℝ))
    (Cfr lam ell N mu : ℝ) (hCfr : 1 ≤ Cfr) (hell : 0 < ell) (hellN : ell < N)
include hD hq hM hCfr hell hellN

/-- Every time of the actual complete-row source has the genuine tilted
exceptional bound. All mass-law and local cancellation premises are
discharged by the true complete packet construction. -/
theorem completeSourceMass_prior_tilted_tail (hk : 2 ≤ k) (T) (hT : 0 ≤ T)
    (hsmall : T*(highRowTotalMass (completeSourceRows C k D M q Cfr lam ell N mu).rowMass /
      highCenterMix C)/historyReferenceRho (3^d) ≤ 1/(2+8*(3^d:ℕ)^2))
    (n : ℕ) (epsilon)
    (hepsilon : 8*highHistoryMassParameter d k C.densityLower C.densityUpper*n ≤ epsilon)
    (t) (ht : t ∈ Icc 0 T) :
    (massPowerTilt
      (historyMarkedPrior _ (3^d) t
        (highUnionLaw (completeSourceRows C k D M q Cfr lam ell N mu) (highCenterMix C))
        (highUnionActivation (completeSourceRows C k D M q Cfr lam ell N mu) (highCenterMix C)))
      (highUnionSourceMass C (completeSourceRows C k D M q Cfr lam ell N mu)) n).real
      {h | epsilon < |highUnionSourceMass C (completeSourceRows C k D M q Cfr lam ell N mu) h-1|} ≤
      2*Real.exp (-epsilon^2/(8*highHistoryMassParameter d k C.densityLower C.densityUpper)) := by
  have G := completeSourceRows_guards C k D M q hD hq hM Cfr lam ell N mu hCfr hell hellN
  exact massPowerTilt_abs_event_eq_of_massLaw _ _ _ (highUnionSourceMass_measurable C _ G) n
    (completeSourceMass_prior_law C hD hq hM Cfr lam ell N mu hCfr hell hellN T hT hsmall t ht) epsilon ▸ highUnionSourceMass_reference_tilted_tail C _ G hk n epsilon hepsilon

end Pointwise

/-- The fixed canonical source coefficient; it depends only on model constants. -/
def highCompleteSourceSaddleCoefficient (C : ModelConstants d) :=
  lowerSaddleCoefficient C.smoothness d (densityIntervalExponent C.densityLower C.densityUpper)

def highCompleteSourceSaddleTheta (C : ModelConstants d) :=
  lowerSaddleTheta C.smoothness d (densityIntervalExponent C.densityLower C.densityUpper)

/-- The actual geometric envelope for the complete-row tilted bad mass. -/
def highCompleteSourceSaddleTail (C : ModelConstants d) (Cω cm) (n : ℕ) :=
  lowerSaddleExceptionalTail d (highCompleteSourceSaddleCoefficient C) (highCompleteSourceSaddleTheta C) Cω
    (cm^2/(8*highHistoryMassMomentConstant d C.densityLower C.densityUpper)) n

end
end NearlyMinimax
