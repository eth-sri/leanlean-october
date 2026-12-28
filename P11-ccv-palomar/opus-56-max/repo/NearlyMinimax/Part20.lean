module

public import Mathlib
public import NearlyMinimax.PaperGoals
public import NearlyMinimax.Part03
public import NearlyMinimax.Part09
public import NearlyMinimax.Part11
public import NearlyMinimax.Part14
public import NearlyMinimax.Part15
public import NearlyMinimax.Part16

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology RealInnerProductSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

namespace NearlyMinimax
section
attribute [local instance] Classical.propDecidable
section
variable {ι J : Type*} [Fintype ι] [DecidableEq ι] [Fintype J]
  [MeasurableSpace ι] [MeasurableSingletonClass ι]

end

section Reference
variable {ι J Z : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace ι]
  [MeasurableSingletonClass ι] [Fintype J] [MeasurableSpace J] [MeasurableSingletonClass J]
  [MeasurableSpace Z]

def responseTensorWeight (q C) (weights : J → ℝ)
    (A : Z → ι → ι → ℝ) (e : Z × J × HighResponseMarkIndex ι q) :=
  weights e.2.1 * highResponseMarkWeight C q (A e.1) e.2.2

/-- Actual absolute-reference all-count raw response action is bounded by
its true variation mass and an η² Taylor factor. The variation is an
integral of the constructed signed atom weights. -/
theorem responseTensor_reference_all_count_bound
    (σ) [IsFiniteMeasure σ] (q) (hn : 1 ≤ n)
    (C a V η ρ pPlus) (hC : 0 < C) (ha : 0 < a) (hη : 0 ≤ η)
    (hρ : 0 ≤ ρ) (hηρ : η ≤ ρ/2) (hpPlus : 0 ≤ pPlus)
    (weights : J → ℝ) (A : Z → ι → ι → ℝ)
    (hm : Measurable (responseTensorWeight q C weights A))
    (hi : Integrable (responseTensorWeight q C weights A) (σ.prod Measure.count))
    (hpos : 0 < signedMarkMass (σ.prod Measure.count) (responseTensorWeight q C weights A))
    (pReset : Z → J → Fin n → ℝ)
    (hmReset : ∀ e i, Measurable fun ζ => pReset ζ e i)
    (hReset : ∀ ζ e i, |pReset ζ e i| ≤ pPlus)
    (g w φ c)
    (hc : ∑ γ, |c γ| ≤ C⁻¹) (hg : ∀ i, |g i| ≤ ρ/2) (hw : ∀ i, |w i| ≤ 1)
    (hφ : ∀ v : ι → ℝ, ∑ γ, |v γ| ≤ C⁻¹ → ∀ i, |∑ γ, φ i γ*v γ| ≤ 1)
    (hp : ∀ f, |f| ≤ ρ → ∀ y, 0 ≤ ternaryMass a f V y)
    (y) :
    |highMarkedResponseAction
      (absoluteMarkLaw (σ.prod Measure.count) (responseTensorWeight q C weights A))
      (absoluteActivation (σ.prod Measure.count) (responseTensorWeight q C weights A)) a V η
      (fun e => pReset e.1 e.2.1)
      (fun e => coefficientReset c (highResponseMarkAtom C q e.2.2).2 (highResponseMarkAtom C q e.2.2).1)
      g w φ y| ≤
      pPlus^n * highSeparatedDerivativeBudget a ρ * n^2 * η^2 *
        signedMarkMass (σ.prod Measure.count) (responseTensorWeight q C weights A) := by
  let ν : Measure (Z × J × HighResponseMarkIndex ι q) := σ.prod Measure.count
  let W := responseTensorWeight q C weights A
  let Φ := fun v => highResponseProduct a V η g w φ v y
  let O : Z × J × HighResponseMarkIndex ι q → ℝ := fun e => (∏ i, pReset e.1 e.2.1 i) *
    Φ (coefficientReset c (highResponseMarkAtom C q e.2.2).2 (highResponseMarkAtom C q e.2.2).1)
  let K := pPlus^n * highSeparatedDerivativeBudget a ρ * n^2 * η^2
  have hResetJoint (i) : Measurable fun e : Z × J × HighResponseMarkIndex ι q => pReset e.1 e.2.1 i :=
    measurable_from_prod_countable_left fun e => hmReset e.1 i
  have hCoef (γ) : Measurable fun e : Z × J × HighResponseMarkIndex ι q =>
      coefficientReset c _ _ γ :=
    (measurable_of_countable fun e =>
      coefficientReset c (highResponseMarkAtom C q e.2).2 (highResponseMarkAtom C q e.2).1 γ).comp measurable_snd
  have hO : Measurable O := (Finset.measurable_fun_prod _ fun i _ => hResetJoint i).mul
    (highMarkedResponseProduct_measurable a V η _ hCoef g w φ y)
  have hΦ r :
      |Φ (coefficientReset c (highResponseMarkAtom C q r).2 (highResponseMarkAtom C q r).1)| ≤ 1 := by
    have hb := coefficientReset_mem_ball C c (highResponseMarkAtom C q r).2
      (highResponseMarkAtom C q r).1 (responseNode_mem_unit q r.2.2) hc
      (covarianceAtom_mem_ball C hC _ _ _ _)
    apply highMarkedResponseProduct_abs_le_one a V η ha.ne' g w φ _
    intro i b
    apply hp _
    change |g i+η*w i*∑ γ, φ i γ*coefficientReset c
      _ _ γ| ≤ ρ
    have hh : |η*w i*∑ γ, φ i γ*coefficientReset c
        (highResponseMarkAtom C q r).2 (highResponseMarkAtom C q r).1 γ| ≤ η := by
      rw [abs_mul,abs_mul,abs_of_nonneg hη]
      have := mul_le_mul (hw i) (hφ _ hb i) (abs_nonneg _) (by simp)
      nlinarith
    grind
  have hOb (e) : ‖O e‖ ≤ pPlus^n := by
    change |(∏ i, pReset e.1 e.2.1 i)*Φ _| ≤ _
    rw [abs_mul]
    exact (mul_le_mul (finite_density_product_abs_bound _ pPlus hpPlus (by grind))
      (hΦ e.2.2) (abs_nonneg _) (by positivity)).trans_eq (mul_one _)
  have hWO := hi.mul_bdd hO.aestronglyMeasurable (Filter.Eventually.of_forall hOb)
  have hSlice (ζ) : |∫ e : J × HighResponseMarkIndex ι q, W (ζ,e)*O (ζ,e) ∂Measure.count| ≤
      K * ∫ e : J × HighResponseMarkIndex ι q, |W (ζ,e)| ∂Measure.count := by
    simp only [integral_count]
    simpa only [W, K, responseTensorWeight, mul_assoc] using
      (by
        have he : ∑ e : J × HighResponseMarkIndex ι q,
            weights e.1 * highResponseMarkWeight C q (A ζ) e.2 * (∏ i, (pReset ζ) e.1 i) *
              highResponseProduct a V η g w φ
                (coefficientReset c (highResponseMarkAtom C q e.2).2
                  (highResponseMarkAtom C q e.2).1) y =
            highDensityResponseAction q C weights (fun _ => (A ζ)) c
              (fun e => ∏ i, (pReset ζ) e i) fun v => highResponseProduct a V η g w φ v y := by
          rw [Fintype.sum_prod_type]
          congr with e
          have hh r :
              weights e * highResponseMarkWeight C q (A ζ) r * (∏ i, (pReset ζ) e i) *
                highResponseProduct a V η g w φ
                  (coefficientReset c (highResponseMarkAtom C q r).2 (highResponseMarkAtom C q r).1) y =
              weights e*(∏ i, (pReset ζ) e i) * (highResponseMarkWeight C q (A ζ) r *
                highResponseProduct a V η g w φ
                  (coefficientReset c (highResponseMarkAtom C q r).2 (highResponseMarkAtom C q r).1) y) := by ring
          simp only [hh, ← Finset.mul_sum]
          rw [highResponseMark_action q C (A ζ) c fun v => highResponseProduct a V η g w φ v y]
        rw [he]
        apply ((by
          apply (Finset.abs_sum_le_sum_abs _ _).trans
          calc
            _ ≤ ∑ e, |weights e| * pPlus ^ n *
                ((2 * C ^ 2 * ∑ k, ∑ l, |(fun x => (A ζ)) e k l|) *
                  highLocalDerivativeConstant q a ρ * n ^ 2 * η ^ 2) := by
              gcongr with e
              rw [abs_mul, abs_mul]
              apply mul_le_mul
                (mul_le_mul_of_nonneg_left
                  (by grind [finite_density_product_abs_bound]) (abs_nonneg _))
                _ (abs_nonneg _) (by positivity)
              exact (high_response_matrix_all_count_bound q hn C a V η ρ hC ha hη hρ hηρ
                _ g w φ c y hc hg hw hφ hp).trans_eq (by
                  unfold highLocalDerivativeConstant
                  ring)
            _ = _ := by
              unfold highResponsePacketCost
              rw [Finset.mul_sum, Finset.sum_mul]
              grind : |highDensityResponseAction q C weights (fun x => (A ζ)) c (fun e => ∏ i, (pReset ζ) e i)
          fun c => highResponseProduct a V η g w φ c y| ≤
          pPlus ^ n * highResponsePacketCost C weights (fun x => (A ζ)) *
            (highLocalDerivativeConstant q a ρ * n ^ 2 * η ^ 2))).trans_eq
        rw [Fintype.sum_prod_type]
        simp only [abs_mul]
        simp_rw [← Finset.mul_sum]
        rw [highResponseMark_variation q C (A ζ)]
        unfold highResponsePacketCost highLocalDerivativeConstant highSeparatedDerivativeBudget
        rw [← Finset.sum_mul, ← Finset.sum_mul]
        ring : |∑ e : J × HighResponseMarkIndex ι q,
        weights e.1 * highResponseMarkWeight C q (A ζ) e.2 * (∏ i, (pReset ζ) e.1 i) *
          highResponseProduct a V η g w φ
            (coefficientReset c (highResponseMarkAtom C q e.2).2
              (highResponseMarkAtom C q e.2).1) y| ≤
        pPlus^n * highSeparatedDerivativeBudget a ρ * n^2 * η^2 *
          ∑ e : J × HighResponseMarkIndex ι q, |weights e.1 * highResponseMarkWeight C q (A ζ) e.2|)
  unfold highMarkedResponseAction
  have he : (fun e => absoluteActivation ν W e * (∏ i, pReset e.1 e.2.1 i) *
      highResponseProduct a V η g w φ
        (coefficientReset c (highResponseMarkAtom C q e.2.2).2 (highResponseMarkAtom C q e.2.2).1) y) =
      fun e => absoluteActivation ν W e * O e := by grind
  rw [he,absoluteMarkLaw_activation_integral ν W hm hpos O,integral_prod _ hWO]
  apply abs_integral_le_integral_abs.trans
  apply (integral_mono hWO.integral_prod_left.abs (hi.abs.integral_prod_left.const_mul K) hSlice).trans_eq
  rw [integral_const_mul, ← integral_prod _ hi.abs]
  rfl

end Reference

/-- Response-independent raw densities and actual uncentered response
cancellation imply canonical-history mass indicator cancellation for any
finite tagged row union. -/
theorem highUnionSourceMass_append_indicator_zero_of_density_projection
     [NeZero k] [LinearOrder (HighWindowLabels d k)]
    {I : Type*} [Fintype I] {E : I → Type*} [∀ i, MeasurableSpace (E i)]
    [∀ i, StandardBorelSpace (E i)] (C)
    (R : HighUnionRowData d k F I E) (G : HighUnionSourceGuards C M Cfr R)
    (hpos : ∀ i, 0 < R.rowMass i)
    (D : I → Type*) [∀ i, MeasurableSpace (D i)]
    (project : (i : I) → E i → D i) (lift : (i : I) → D i → E i)
    (hlift : ∀ i, Measurable (lift i))
    (hSlope : ∀ j i e x, R.rowSlope j i e x = R.rowSlope j i (lift i (project i e)) x)
    (hIntercept : ∀ i e, R.rowIntercept i e = R.rowIntercept i (lift i (project i e)))
    (hRowZero : ∀ i, ∀ H, Measurable H → ∀ L,
      (∀ z, ‖H z‖ ≤ L) → ∫ e, R.rowActivation i e * H (project i e) ∂(R.rowLaw i) = 0)
    (j)
    (h : HistoryMarked _ (HighUnionMark E))
    (S) (hS : MeasurableSet S) :
    ∫ e, S.indicator (fun _ => 1)
      (highUnionSourceMass C R (historyMarkedAppend
        _
        (fun {_ _} h => highNeighborLabels_symmetric d k _ _ h) j (h,e))) *
      highUnionActivation R (highCenterMix C) e ∂highUnionLaw R (highCenterMix C) = 0 := by
  letI : StandardBorelSpace (HighUnionMark E) := highUnionMark_standardBorel
  let Fobs := fun e => S.indicator (fun _ => (1 : ℝ))
    (highUnionSourceMass C R (historyMarkedAppend
      _
      (fun {_ _} h => highNeighborLabels_symmetric d k _ _ h) j (h,e)))
  have hF : Measurable Fobs := (measurable_const.indicator hS).comp
    ((highUnionSourceMass_measurable C R G).comp
      ((historyMarkedAppend_measurable _ _ j).comp (measurable_const.prodMk measurable_id)))
  have hFbound (e) : ‖Fobs e‖ ≤ 1 :=
    (norm_indicator_le_norm_self _ _).trans_eq (by simp)
  have hmass i e :
      highUnionSourceMass C R (historyMarkedAppend
        _
        (fun {_ _} h => highNeighborLabels_symmetric d k _ _ h) j (h,Sum.inl ⟨i,e⟩)) =
      highUnionSourceMass C R (historyMarkedAppend
        _
        (fun {_ _} h => highNeighborLabels_symmetric d k _ _ h) j
          (h,Sum.inl ⟨i,lift i (project i e)⟩)) := by
    apply integral_congr_ae
    filter_upwards [] with x
    change (highUnionSourceState C R _).1 x = (highUnionSourceState C R _).1 x
    rw [highUnionSourceState_append,highUnionSourceState_append]
    change (if x ∈ highTorusPatch d k j then R.rowSlope j i e x * _ + R.rowIntercept i e else _) =
      if x ∈ highTorusPatch d k j then R.rowSlope j i (lift i _) x * _ +
        R.rowIntercept i (lift i _) else _
    grind
  have hrow i : ∫ e, R.rowActivation i e * Fobs (Sum.inl ⟨i,e⟩) ∂(R.rowLaw i) = 0 := by
    calc
      _ = _ :=
        by grind
      _ = 0 := hRowZero i (fun z => Fobs (Sum.inl ⟨i,lift i z⟩)) (hF.comp
      (measurable_inl.comp ((rowSigmaMk_measurable i).comp (hlift i)))) 1 (by grind)
  calc
    _ = ∫ e, highUnionActivation R (highCenterMix C) e * Fobs e ∂highUnionLaw R (highCenterMix C) :=
      by grind
    _ = ∑ i, ∫ e, R.rowActivation i e * Fobs (Sum.inl ⟨i,e⟩) ∂(R.rowLaw i) :=
      highUnionSource_bounded_action C R G hpos Fobs hF 1 hFbound
    _ = 0 := by simp_all

abbrev SourceRowDensityMark (d D M q a b C lam ℓ N μ) :
    SourceRowIndex d D M q a b C lam ℓ N μ → Type
  | .inl p => FinePairRowDensityMark d D M p
  | .inr (.inl _) => Unit × HighDensityMarkIndex D 1 D
  | .inr (.inr i) => HigherBandCarrier d (higherBandFamilyTarget i.val) i.val.2 ×
      HighDensityMarkIndex (higherBandFamilyGuardDegree M i.val) (higherBandFamilyTarget i.val) D

instance sourceRowDensityMark_measurable (d D M q : ℕ) (a b C lam ℓ N μ : ℝ)
    (i : SourceRowIndex d D M q a b C lam ℓ N μ) :
    MeasurableSpace (SourceRowDensityMark d D M q a b C lam ℓ N μ i) := by
  cases i with
  | inl p => infer_instance
  | inr i => cases i <;> unfold SourceRowDensityMark <;> infer_instance

def sourceRowDensityProj (d D M q a b C lam ℓ N μ) :
    (i : SourceRowIndex d D M q a b C lam ℓ N μ) →
      SourceRowMark d D M q a b C lam ℓ N μ i → SourceRowDensityMark d D M q a b C lam ℓ N μ i
  | .inl p => finePairRowDensityProj d D M q p
  | .inr (.inl _) => fun e => (e.1,e.2.1)
  | .inr (.inr _) => fun e => (e.1,e.2.1)

def sourceRowDensityLift (d D M q a b C lam ℓ N μ)
    (r : HighResponseMarkIndex (HighFrameIndex d D) q) :
    (i : SourceRowIndex d D M q a b C lam ℓ N μ) →
      SourceRowDensityMark d D M q a b C lam ℓ N μ i → SourceRowMark d D M q a b C lam ℓ N μ i
  | .inl p => finePairRowWithResponse d D M q p r
  | .inr (.inl _) => fun e => (e.1,(e.2,r))
  | .inr (.inr _) => fun e => (e.1,(e.2,r))

theorem sourceRowDensityLift_measurable (d D M q a b C lam ℓ N μ r i) :
    Measurable (sourceRowDensityLift d D M q a b C lam ℓ N μ r i) := by
  cases i with
  | inl p => cases p <;> exact measurable_fst.prodMk (measurable_snd.prodMk measurable_const)
  | inr i => cases i <;> exact measurable_fst.prodMk (measurable_snd.prodMk measurable_const)

theorem sourceRow_density_projection_slope (d k D M q a b C lam ℓ N μ r j i e x) :
    (sourceRowData d k D M q a b C lam ℓ N μ).rowSlope j i e x =
    (sourceRowData d k D M q a b C lam ℓ N μ).rowSlope j i
      (sourceRowDensityLift d D M q a b C lam ℓ N μ r i
        (sourceRowDensityProj d D M q a b C lam ℓ N μ i e)) x := by
  cases i with
  | inl p => cases p <;> rfl
  | inr i => cases i <;> rfl

theorem sourceRow_density_projection_intercept (d k D M q a b C lam ℓ N μ r i e) :
    (sourceRowData d k D M q a b C lam ℓ N μ).rowIntercept i e =
    (sourceRowData d k D M q a b C lam ℓ N μ).rowIntercept i
      (sourceRowDensityLift d D M q a b C lam ℓ N μ r i
        (sourceRowDensityProj d D M q a b C lam ℓ N μ i e)) := by
  cases i with
  | inl p => cases p <;> rfl
  | inr i => cases i <;> rfl

theorem sourceRow_density_observable_zero (d) [NeZero d] (k D M q a b C lam ℓ N μ)
    (hpos : ∀ i, 0 < (sourceRowData d k D M q a b C lam ℓ N μ).rowMass i)
    (i H) (hH : Measurable H)
    (B) (hB : ∀ z, ‖H z‖ ≤ B) :
    ∫ e, (sourceRowData d k D M q a b C lam ℓ N μ).rowActivation i e *
      H (sourceRowDensityProj d D M q a b C lam ℓ N μ i e)
      ∂(sourceRowData d k D M q a b C lam ℓ N μ).rowLaw i = 0 := by
  cases i with
  | inl p =>
    exact finePairRow_density_observable_zero d D M q a b C ℓ N
      (fun p => hpos (Sum.inl p)) p H hH B hB
  | inr i =>
    cases i with
    | inl _ =>
      exact highPacketAbsoluteLaw_density_observable_zero _ a b D 1 D q C
        _ (by fun_prop) (integrable_const _)
        (hpos (.inr (.inl ()))) H hH B hB
    | inr i =>
      have higherBandRow_density_observable_zero (r m T fine) (hT : 1 ≤ T) (hpos : 0 < higherBandRowMass d r m D q a b C lam ℓ T fine) (H) (hH : Measurable H) (hB : ∀ z, ‖H z‖ ≤ B) : ∫ e, higherBandRowActivation d r m D q a b C lam ℓ T fine e * H (e.1,e.2.1)
        ∂higherBandRowLaw d r m D q a b C lam ℓ T fine = 0 := by
        letI := higherBandCarrierMeasure_finite d r ℓ T hT fine
        exact highPacketAbsoluteLaw_density_observable_zero _ a b m r D q C _
          (higherBandCarrierAmplitude_measurable d r D lam fine)
          (higherBandCarrierAmplitude_cost_integrable d r D lam ℓ T hT fine)
          hpos H hH B hB
      exact higherBandRow_density_observable_zero _
        _
        _ i.val.2 i.property.1
        (hpos (.inr (.inr i))) H hH hB

theorem sourceRowMass_positive_actual (d) [NeZero d] (k D M q)
    (hD : 3 ≤ D) (hq : 1 ≤ q) (a b) (ha : 0 < a) (hab : a < b)
    (C) (hC : 0 < C) (lam ℓ N μ) (hℓ : 0 < ℓ) (hℓN : ℓ < N)
    (i) :
    0 < (sourceRowData d k D M q a b C lam ℓ N μ).rowMass i := by
  cases i with
  | inl p => exact finePairRowMass_positive d D hD M q hq a b ha hab C hC ℓ N hℓ hℓN p
  | inr i =>
    cases i with
    | inl _ => exact singletonRowMass_positive d D q hq a b ha hab C hC
    | inr i => exact higherBandFamily_mass_positive d k D M q a b C lam ℓ N μ i

/-- Genuine canonical append annihilation for the complete actual source
family, with only the original construction's numerical guards. -/
theorem completeSourceMass_append_indicator_zero {d k D M q : ℕ}
    [NeZero d] [NeZero k] [LinearOrder (HighWindowLabels d k)]
    (C) (hD : 3 ≤ D) (hq : 1 ≤ q)
    (hM : highCenterResolutionThreshold C ≤ M)
    (Cfr lam ℓ N μ) (hCfr : 1 ≤ Cfr) (hℓ : 0 < ℓ) (hℓN : ℓ < N)
    (j h S) (hS : MeasurableSet S) :
    ∫ e, S.indicator (fun _ => 1)
      (highUnionSourceMass C (completeSourceRows C k D M q Cfr lam ℓ N μ)
        (historyMarkedAppend _
          (fun {_ _} h => highNeighborLabels_symmetric d k _ _ h) j (h,e))) *
      highUnionActivation (completeSourceRows C k D M q Cfr lam ℓ N μ) (highCenterMix C) e
      ∂highUnionLaw (completeSourceRows C k D M q Cfr lam ℓ N μ) (highCenterMix C) = 0 := by
  let a := C.densityLower+1/M
  let b := C.densityUpper-1/M
  have ha := high_source_interval_numeric C _ hM
  have hpos := sourceRowMass_positive_actual d k D M q hD hq a b ha.1 ha.2 Cfr (by linarith) lam ℓ N μ hℓ hℓN
  let β₀ : HighFrameIndex d D := ⟨fun _ => 0,by simp⟩
  let r₀ : HighResponseMarkIndex _ q := ((β₀,β₀),(false,false),0)
  exact highUnionSourceMass_append_indicator_zero_of_density_projection C (completeSourceRows C k D M q Cfr lam ℓ N μ)
    (completeSourceRows_guards C k D M q hD hq hM Cfr lam ℓ N μ hCfr hℓ hℓN) hpos
    _
    _
    _
    (by simp [sourceRowDensityLift_measurable])
    (sourceRow_density_projection_slope d k D M q a b Cfr lam ℓ N μ r₀)
    (sourceRow_density_projection_intercept d k D M q a b Cfr lam ℓ N μ r₀)
    (sourceRow_density_observable_zero d k D M q a b Cfr lam ℓ N μ hpos) j h S hS

section Packet
variable {Z ι : Type*} [MeasurableSpace Z] [Fintype ι] [DecidableEq ι]
  [MeasurableSpace ι] [MeasurableSingletonClass ι]

theorem highPacket_reference_all_count_bound
    (σ) [IsFiniteMeasure σ] (ad bd m r D q) (hn : 1 ≤ n)
    (C a V η ρ pPlus) (hC : 0 < C) (ha : 0 < a) (hη : 0 ≤ η)
    (hρ : 0 ≤ ρ) (hηρ : η ≤ ρ/2) (hpPlus : 0 ≤ pPlus)
    (A) (hA : ∀ γ δ, Measurable fun ζ => A ζ γ δ)
    (hcost : Integrable (separatedMatrixCost A) σ)
    (hpos : 0 < highPacketMarkMass σ ad bd m r D q C A)
    (reset : Z × HighDensityMarkIndex m r D → Fin n → ℝ)
    (hmReset : ∀ i, Measurable fun e => reset e i)
    (hReset : ∀ e i, |reset e i| ≤ pPlus)
    (g w φ c)
    (hc : ∑ γ, |c γ| ≤ C⁻¹) (hg : ∀ i, |g i| ≤ ρ/2) (hw : ∀ i, |w i| ≤ 1)
    (hφ : ∀ v : ι → ℝ, ∑ γ, |v γ| ≤ C⁻¹ → ∀ i, |∑ γ, φ i γ*v γ| ≤ 1)
    (hp : ∀ f, |f| ≤ ρ → ∀ y, 0 ≤ ternaryMass a f V y) (y) :
    |highMarkedResponseAction (highPacketAbsoluteLaw σ ad bd m r D q C A)
      (highPacketActivation σ ad bd m r D q C A) a V η
      (fun e => reset (e.1,e.2.1))
      (fun e => coefficientReset c (highResponseMarkAtom C q e.2.2).2
        (highResponseMarkAtom 0 q e.2.2).1) g w φ y| ≤
      pPlus^n*highSeparatedDerivativeBudget a ρ*n^2*η^2*
        highPacketMarkMass σ ad bd m r D q C A := responseTensor_reference_all_count_bound σ q hn C a V η ρ pPlus hC ha hη hρ hηρ hpPlus
    _ A
    (highPacketMarkWeight_measurable ad bd m r D q C A hA)
    (highPacketMarkWeight_integrable σ ad bd m r D q C A hA hcost) hpos
    (fun ζ e => reset _)
    (by fun_prop)
    (by grind) g w φ c hc hg hw hφ hp y

theorem finePairPacket_reference_all_count_bound
    (σ) [IsFiniteMeasure σ] (ad bd M q) (hn : 1 ≤ n)
    (C a V η ρ pPlus) (hC : 0 < C) (ha : 0 < a) (hη : 0 ≤ η)
    (hρ : 0 ≤ ρ) (hηρ : η ≤ ρ/2) (hpPlus : 0 ≤ pPlus)
    (A) (hA : ∀ γ δ, Measurable fun ζ => A ζ γ δ)
    (hcost : Integrable (separatedMatrixCost A) σ)
    (hpos : 0 < finePairPacketMarkMass σ ad bd M q C A)
    (reset : Z × FinePairDensityIndex M → Fin n → ℝ)
    (hmReset : ∀ i, Measurable fun e => reset e i)
    (hReset : ∀ e i, |reset e i| ≤ pPlus)
    (g w φ c)
    (hc : ∑ γ, |c γ| ≤ C⁻¹) (hg : ∀ i, |g i| ≤ ρ/2) (hw : ∀ i, |w i| ≤ 1)
    (hφ : ∀ v : ι → ℝ, ∑ γ, |v γ| ≤ C⁻¹ → ∀ i, |∑ γ, φ i γ*v γ| ≤ 1)
    (hp : ∀ f, |f| ≤ ρ → ∀ y, 0 ≤ ternaryMass a f V y) (y) :
    |highMarkedResponseAction (finePairPacketAbsoluteLaw σ ad bd M q C A)
      (finePairPacketActivation σ ad bd M q C A) a V η
      (fun e => reset (e.1,e.2.1))
      (fun e => coefficientReset c (finePairPacketResponseVector M q C e)
        (finePairPacketResponseTime M q e)) g w φ y| ≤
      pPlus^n*highSeparatedDerivativeBudget a ρ*n^2*η^2*
        finePairPacketMarkMass σ ad bd M q C A := responseTensor_reference_all_count_bound σ q hn C a V η ρ pPlus hC ha hη hρ hηρ hpPlus
    _ A
    (finePairPacketWeight_measurable ad bd M q C A hA)
    (finePairPacketWeight_integrable σ ad bd M q C A hA hcost) hpos
    (fun ζ e => reset _)
    (by fun_prop)
    (by grind) g w φ c hc hg hw hφ hp y

end Packet

/-- All rows of the actual complete source satisfy the same Taylor cap,
with their own true variation masses. In particular this holds for sample
counts exceeding the exterior selector degree. -/
theorem sourceRow_reference_all_count_bound
    (d) [NeZero d] (k D M q) (hn : 1 ≤ n)
    (ad bd C lam ℓ N μ a V η ρ pPlus)
    (hC : 0 < C) (ha : 0 < a) (hη : 0 ≤ η) (hρ : 0 ≤ ρ)
    (hηρ : η ≤ ρ/2) (hpPlus : 0 ≤ pPlus)
    (hpos : ∀ i, 0 < (sourceRowData d k D M q ad bd C lam ℓ N μ).rowMass i)
    (i)
    (reset : SourceRowDensityMark d D M q ad bd C lam ℓ N μ i → Fin n → ℝ)
    (hmReset : ∀ u, Measurable fun e => reset e u)
    (hReset : ∀ e u, |reset e u| ≤ pPlus)
    (g w φ c) (hc : ∑ γ, |c γ| ≤ C⁻¹)
    (hg : ∀ u, |g u| ≤ ρ/2) (hw : ∀ u, |w u| ≤ 1)
    (hφ : ∀ v : HighFrameIndex d D → ℝ, ∑ γ, |v γ| ≤ C⁻¹ →
      ∀ u, |∑ γ, φ u γ*v γ| ≤ 1)
    (hp : ∀ f, |f| ≤ ρ → ∀ y, 0 ≤ ternaryMass a f V y) (y) :
    |highMarkedResponseAction ((sourceRowData d k D M q ad bd C lam ℓ N μ).rowLaw i)
      ((sourceRowData d k D M q ad bd C lam ℓ N μ).rowActivation i) a V η
      (fun e => reset (sourceRowDensityProj d D M q ad bd C lam ℓ N μ i e))
      (fun e => coefficientReset c
        ((sourceRowData d k D M q ad bd C lam ℓ N μ).rowVector i e)
        ((sourceRowData d k D M q ad bd C lam ℓ N μ).rowTime i e)) g w φ y| ≤
      pPlus^n*highSeparatedDerivativeBudget a ρ*n^2*η^2*
        (sourceRowData d k D M q ad bd C lam ℓ N μ).rowMass i := by
  cases i with
  | inl p =>
    cases p
    · exact highPacket_reference_all_count_bound _ ad bd D 2 D q hn
        C a V η ρ pPlus hC ha hη hρ hηρ hpPlus
        _ (by fun_prop) (integrable_const _)
        (hpos (.inl .unit)) reset hmReset hReset g w φ c hc hg hw hφ hp y
    · exact highPacket_reference_all_count_bound _ ad bd D 2 D q hn
        C a V η ρ pPlus hC ha hη hρ hηρ hpPlus
        _
        (finePairTimeMatrix_measurable d _) (finePairTimeMatrix_cost_integrable d 0 ℓ _)
        (hpos (.inl .coarse)) reset hmReset hReset g w φ c hc hg hw hφ hp y
    · exact finePairPacket_reference_all_count_bound _ ad bd M q hn
        C a V η ρ pPlus hC ha hη hρ hηρ hpPlus
        _
        (finePairTimeMatrix_measurable d _) (finePairTimeMatrix_cost_integrable d ℓ N _)
        (hpos (.inl .fine)) reset hmReset hReset g w φ c hc hg hw hφ hp y
  | inr i =>
    cases i with
    | inl _ =>
      exact highPacket_reference_all_count_bound _ ad bd D 1 D q hn
        C a V η ρ pPlus hC ha hη hρ hηρ hpPlus
        _ (by fun_prop) (integrable_const _)
        (hpos (.inr (.inl ()))) reset hmReset hReset g w φ c hc hg hw hφ hp y
    | inr i =>
      let r := higherBandFamilyTarget i.val
      let T := higherBandFamilyUpper d ℓ N μ i.val
      letI := higherBandCarrierMeasure_finite d r ℓ T i.property.1 i.val.2
      exact highPacket_reference_all_count_bound _
        ad bd (higherBandFamilyGuardDegree M i.val) r D q hn C a V η ρ pPlus hC ha hη hρ hηρ hpPlus
        _
        (higherBandCarrierAmplitude_measurable d r D lam i.val.2)
        (higherBandCarrierAmplitude_cost_integrable d r D lam ℓ T i.property.1 i.val.2)
        (hpos (.inr (.inr i))) reset hmReset hReset g w φ c hc hg hw hφ hp y

section
variable {d k F : ℕ} {I : Type*} [Fintype I] {E : I → Type*}
  [∀ i, MeasurableSpace (E i)] [NeZero k] [LinearOrder (HighWindowLabels d k)]
  (C : ModelConstants d) (R : HighUnionRowData d k F I E)

def highUnionSourceRegression (η h x) :=
  highFrameField d k η (fun j => highFramePolynomial ((highUnionSourceState C R h).2 j)) x

theorem highUnionSourceRegression_joint_measurable [∀ i, StandardBorelSpace (E i)]
     (G : HighUnionSourceGuards C M Cfr R) (η) :
    Measurable fun hx : HistoryMarked _
      (HighUnionMark E) × Covariate d => highUnionSourceRegression C R η hx.1 hx.2 :=
          highFrameField_joint_measurable d k F η
    (fun h => (highUnionSourceState C R h).2) (measurable_snd.comp ((historyMarkedRawState_measurable _
        _
        (highUnionRawUpdate_measurable R G.slope_measurable G.intercept_measurable
          G.vector_measurable G.time_measurable _) highUnionVacuum)))

end

end

section
variable {Ω : Type*} [MeasurableSpace Ω]

theorem highRawDensityMass_joint_measurable (p : Ω → Covariate d → ℝ)
    (hp : Measurable (Function.uncurry p)) :
    Measurable fun ω => highRawDensityMass (p ω) := by
  let _ := cubeVolume_isProbability d
  exact hp.stronglyMeasurable.integral_prod_right.measurable

theorem ternaryMass_joint_measurable [MeasurableSpace α]
    (a V F) (hF : Measurable F) :
    Measurable fun z : α × Fin 3 => ternaryMass a (F z.1) V z.2 := measurable_from_prod_countable_left fun y =>
    ternaryMass_measurable_comp a V F hF y

theorem highSampleLikelihood_joint_measurable (n a V p F) (hp : Measurable (Function.uncurry p))
    (hF : Measurable (Function.uncurry F)) :
    Measurable fun z : Ω × (Fin n → Covariate d) × (Fin n → Fin 3) =>
      highSampleLikelihood n a V (p z.1) (F z.1) z.2 := by
  have hx i : Measurable
      fun z : Ω × (Fin n → Covariate d) × (Fin n → Fin 3) => (z.1, z.2.1 i) :=
    by fun_prop
  have hy i : Measurable
      fun z : Ω × (Fin n → Covariate d) × (Fin n → Fin 3) => z.2.2 i :=
    by fun_prop
  exact ((Finset.measurable_prod _ (fun i _ => hp.comp (hx i))).div
    (((highRawDensityMass_joint_measurable p hp).comp measurable_fst).pow_const n)).mul
    (Finset.measurable_prod _ (fun i _ =>
      (ternaryMass_joint_measurable a V (Function.uncurry F) hF).comp
        ((hx i).prodMk (hy i))))

/-- Fixed reference measure for the full design/finite-response experiment. -/
def highSampleReference (d n) : Measure ((Fin n → Covariate d) × (Fin n → Fin 3)) :=
  (Measure.pi fun _ => cubeVolume d).prod Measure.count

instance highSampleReference_isFinite (d n : ℕ) : IsFiniteMeasure (highSampleReference d n) := by
  let _ := cubeVolume_isProbability d
  unfold highSampleReference
  infer_instance

/-- The joint sample kernel carries exactly the normalized raw likelihood. -/
def highSampleIndexKernel (n) (a V : ℝ)
    (p F : Ω → Covariate d → ℝ) (hp : Measurable (Function.uncurry p))
    (hF : Measurable (Function.uncurry F)) :
    Kernel Ω ((Fin n → Covariate d) × (Fin n → Fin 3)) := by
  exact (Kernel.const Ω (highSampleReference d n)).withDensity
    fun ω z => ENNReal.ofReal (highSampleLikelihood n a V (p ω) (F ω) z)

theorem highSampleIndexKernel_apply (n a V p F hp hF) (ω : Ω) :
    highSampleIndexKernel n a V p F hp hF ω =
      (highSampleReference d n).withDensity
        fun z => ENNReal.ofReal (highSampleLikelihood n a V (p ω) (F ω) z) := by
  have hl : Measurable (Function.uncurry fun ω z =>
      ENNReal.ofReal (highSampleLikelihood n a V (p ω) (F ω) z)) :=
    ENNReal.measurable_ofReal.comp (highSampleLikelihood_joint_measurable n a V p F hp hF)
  exact Kernel.withDensity_apply _ hl ω

/-- This family is a probability kernel on every raw state, including states
outside the original-model density interval after normalization. -/
theorem highSampleIndexKernel_markov (n a V)
    (p F : Ω → Covariate d → ℝ) (hp hF aRaw bRaw) (haRaw : 0 < aRaw)
    (hraw : ∀ ω x, aRaw ≤ p ω x ∧ p ω x ≤ bRaw) (ha : a ≠ 0)
    (hq : ∀ ω x y, 0 ≤ ternaryMass a (F ω x) V y) :
    IsMarkovKernel (highSampleIndexKernel n a V p F hp hF) := by
  constructor
  intro ω
  have hpω : Measurable (p ω) := hp.of_uncurry_left
  have hFω : Measurable (F ω) := hF.of_uncurry_left
  let hd := normalizedDensityTernaryParameter_design_probability _ hpω aRaw bRaw haRaw
    (by simp_all)
  let _ := responseSampleIndexKernel_markov n a V _ hFω ha (hq ω)
  rw [highSampleIndexKernel_apply, highSampleReference, ← highSample_index_density n _ _ hpω hFω a V hd
    (by grind) (haRaw.trans_le
    (highRawDensityMass_mem_Icc _ hpω aRaw bRaw haRaw
      (by simp_all)).1) (hq ω)]
  infer_instance

end

section
variable {Ω : Type*} [MeasurableSpace Ω]

/-- The jointly Borel experiment on the original real observation space. -/
def highRealSampleKernel (n a V)
    (p F : Ω → Covariate d → ℝ) (hp hF) :=
  (highSampleIndexKernel n a V p F hp hF).map (encodeDesignResponse a)

theorem highRealSampleKernel_apply (n a V)
    (p F : Ω → Covariate d → ℝ) (hp hF ω) :
    highRealSampleKernel n a V p F hp hF ω =
      (highSampleIndexKernel n a V p F hp hF ω).map (encodeDesignResponse a) :=
  Kernel.map_apply _ (encodeDesignResponse_measurable a) ω

theorem highRealSampleKernel_markov (n a V)
    (p F : Ω → Covariate d → ℝ) (hp hF aRaw bRaw) (haRaw : 0 < aRaw)
    (hraw : ∀ ω x, aRaw ≤ p ω x ∧ p ω x ≤ bRaw) (ha : a ≠ 0)
    (hq : ∀ ω x y, 0 ≤ ternaryMass a (F ω x) V y) :
    IsMarkovKernel (highRealSampleKernel n a V p F hp hF) := by
  let _ := highSampleIndexKernel_markov n a V p F hp hF aRaw bRaw haRaw hraw ha hq
  exact Kernel.IsMarkovKernel.map _ (encodeDesignResponse_measurable a)

/-- Each fiber is the actual original-model sample law. -/
theorem highRealSampleKernel_eq_sampleLaw (n a V)
    (p F : Ω → Covariate d → ℝ) (hp hF aRaw bRaw) (haRaw : 0 < aRaw)
    (hraw : ∀ ω x, aRaw ≤ p ω x ∧ p ω x ≤ bRaw) (ha)
    (hq : ∀ ω x y, 0 ≤ ternaryMass a _ V y) (ω) :
    highRealSampleKernel n a V p F hp hF ω =
      sampleLaw (normalizedDensityTernaryParameter (p ω) (F ω) a V hF.of_uncurry_left ha (hq ω)) n := by
  rw [highRealSampleKernel_apply]
  have hpω : Measurable (p ω) := hp.of_uncurry_left
  have hFω : Measurable (F ω) := hF.of_uncurry_left
  have hd := normalizedDensityTernaryParameter_design_probability _ hpω aRaw bRaw haRaw
    (by simp_all)
  rw [highSampleIndexKernel_apply, highSampleReference, ← highSample_index_density n _ _ hpω hFω a V hd
    (by grind) (haRaw.trans_le
    (highRawDensityMass_mem_Icc _ hpω aRaw bRaw haRaw
      (by simp_all)).1) (hq ω)]
  exact normalizedDensityTernaryParameter_sample_index_map _ hd n a V _ hFω ha _
end

section
variable {Ω : Type*} [MeasurableSpace Ω]

def massPowerNormalizer (μ : Measure Ω) (m : Ω → ℝ) (n) :=
  ∫ ω, m ω ^ n ∂μ

def massPowerTilt (μ : Measure Ω) (m n) :=
  μ.withDensity fun ω => ENNReal.ofReal (m ω ^ n / massPowerNormalizer μ m n)

theorem massPower_integrable (μ : Measure Ω) [IsProbabilityMeasure μ]
    (m) (hm : Measurable m) (n) (a b : ℝ) (ha : 0 < a)
    (hbound : ∀ ω, a ≤ m ω ∧ m ω ≤ b) : Integrable (fun ω => m ω ^ n) μ := by
  apply (integrable_const _).mono' (by fun_prop)
  apply Filter.Eventually.of_forall
  intro ω
  rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (by grind) n)]
  exact pow_le_pow_left₀ (by grind) (hbound ω).2 n

theorem massPowerNormalizer_pos (μ) [IsProbabilityMeasure μ]
    (m : Ω → ℝ) (hm : Measurable m) (n a b) (ha : 0 < a)
    (hbound : ∀ ω, a ≤ m ω ∧ m ω ≤ b) : 0 < massPowerNormalizer μ m n :=
  (pow_pos ha n).trans_le ((by
    have hi := massPower_integrable μ m hm n a b ha hbound
    constructor
    · simpa [massPowerNormalizer] using integral_mono_ae (by fun_prop) hi
        (Filter.Eventually.of_forall fun ω => pow_le_pow_left₀ ha.le (by grind) n)
    · simpa [massPowerNormalizer] using integral_mono_ae hi (by fun_prop)
        (Filter.Eventually.of_forall fun ω =>
          pow_le_pow_left₀ (by grind) (hbound ω).2 n) : massPowerNormalizer μ m n ∈ Icc (a ^ n) (b ^ n))).1

theorem massPowerTilt_isProbability (μ) [IsProbabilityMeasure μ]
    (m : Ω → ℝ) (hm : Measurable m) (n a b) (ha : 0 < a)
    (hbound : ∀ ω, a ≤ m ω ∧ m ω ≤ b) : IsProbabilityMeasure (massPowerTilt μ m n) := by
  have hG := massPowerNormalizer_pos μ m hm n a b ha hbound
  constructor
  rw [massPowerTilt, withDensity_apply _ MeasurableSet.univ]
  simp
  rw [← ofReal_integral_eq_lintegral_ofReal ((massPower_integrable μ m hm n a b ha hbound).div_const _)
    (Filter.Eventually.of_forall fun ω =>
      div_nonneg (pow_nonneg (by grind) n) hG.le), integral_div]
  change ENNReal.ofReal (massPowerNormalizer μ m n / massPowerNormalizer μ m n) = 1
  rw [div_self hG.ne', ENNReal.ofReal_one]

/-- Equality of actual mass laws makes the power normalizer time independent. -/
theorem massPowerNormalizer_eq_of_massLaw (μ ν) (m : Ω → ℝ)
    (hm : Measurable m) (n) (hlaw : μ.map m = ν.map m) :
    massPowerNormalizer μ m n = massPowerNormalizer ν m n := by
  have hμ := integral_map_of_stronglyMeasurable (μ := μ) hm
    (measurable_id.pow_const n).stronglyMeasurable
  rw [hlaw] at hμ
  exact hμ.symm.trans (integral_map_of_stronglyMeasurable (μ := ν) hm
    (measurable_id.pow_const n).stronglyMeasurable)

/-- The tilted mass law, hence its exceptional mass probabilities, depends
only on the original mass law. -/
theorem massPowerTilt_massLaw_eq (μ ν) (m : Ω → ℝ)
    (hm : Measurable m) (n) (hlaw : μ.map m = ν.map m) :
    (massPowerTilt μ m n).map m = (massPowerTilt ν m n).map m := by
  unfold massPowerTilt
  rw [massPowerNormalizer_eq_of_massLaw μ ν m hm n hlaw]
  have hf : Measurable fun x => ENNReal.ofReal (x ^ n / massPowerNormalizer ν m n) :=
    by fun_prop
  have map_withDensity_pullback (μ : Measure Ω) (f : ℝ → ℝ≥0∞) (hf : Measurable f) : (μ.withDensity fun ω => f (m ω)).map m = (μ.map m).withDensity f := by
    apply Measure.ext_of_lintegral
    intro G hG
    have hfm : Measurable fun ω => f _ := hf.comp hm
    have hGm : Measurable fun ω => G _ := hG.comp hm
    rw [lintegral_map hG hm,
      lintegral_withDensity_eq_lintegral_mul _ hfm hGm,
      lintegral_withDensity_eq_lintegral_mul _ hf hG,
      lintegral_map (hf.mul hG) hm]
    rfl
  rw [map_withDensity_pullback μ _ hf, map_withDensity_pullback ν _ hf, hlaw]

/-- The unnormalized product likelihood appearing in the weak generator. -/
def highRawSampleLikelihood (n a V)
    (p F : Covariate d → ℝ) (z : (Fin n → Covariate d) × (Fin n → Fin 3)) :=
  ∏ i, p (z.1 i) * ternaryMass a (F (z.1 i)) V (z.2 i)

theorem highRawSampleLikelihood_joint_measurable (n a V p F) (hp : Measurable (Function.uncurry p))
    (hF : Measurable (Function.uncurry F)) :
    Measurable fun z : Ω × (Fin n → Covariate d) × (Fin n → Fin 3) =>
      highRawSampleLikelihood n a V (p z.1) (F z.1) z.2 := by
  have hx i : Measurable
      fun z : Ω × (Fin n → Covariate d) × (Fin n → Fin 3) => (z.1, z.2.1 i) :=
    by fun_prop
  have hy i : Measurable
      fun z : Ω × (Fin n → Covariate d) × (Fin n → Fin 3) => z.2.2 i :=
    by fun_prop
  exact Finset.measurable_prod _ (fun i _ => (hp.comp (hx i)).mul
    ((ternaryMass_joint_measurable a V (Function.uncurry F) hF).comp ((hx i).prodMk (hy i))))

instance highSampleIndexKernel_isSFinite {d : ℕ} (n : ℕ) (a V : ℝ)
    (p F : Ω → Covariate d → ℝ) (hp : Measurable (Function.uncurry p))
    (hF : Measurable (Function.uncurry F)) : IsSFiniteKernel (highSampleIndexKernel n a V p F hp hF) := by
  exact Kernel.isSFiniteKernel_withDensity_of_isFiniteKernel _ (by simp)

theorem highSampleLikelihood_mass_cancellation (n a V p F) (hm : highRawDensityMass p ≠ 0)
    (z : (Fin n → Covariate d) × (Fin n → Fin 3)) :
    highRawDensityMass p ^ n * highSampleLikelihood n a V p F z =
      highRawSampleLikelihood n a V p F z := by
  simp [highSampleLikelihood, highRawSampleLikelihood, Finset.prod_mul_distrib]
  field_simp

/-- The actual tilted-prior/sample measure has the raw product likelihood
 divided only by the prior normalizer. -/
theorem massPowerTilt_highSample_compProd (ν) [IsProbabilityMeasure ν]
    (n a V) (p F : Ω → Covariate d → ℝ)
    (hp hF aRaw bRaw) (haRaw : 0 < aRaw)
    (hraw : ∀ ω x, aRaw ≤ p ω x ∧ p ω x ≤ bRaw) :
    (massPowerTilt ν (fun ω => highRawDensityMass (p ω)) n).compProd
      (highSampleIndexKernel n a V p F hp hF) =
      (ν.prod (highSampleReference d n)).withDensity fun z =>
        ENNReal.ofReal (highRawSampleLikelihood n a V (p z.1) (F z.1) z.2 /
          massPowerNormalizer ν (fun ω => highRawDensityMass (p ω)) n) := by
  let m := fun ω => highRawDensityMass (p ω)
  have hm : Measurable m := highRawDensityMass_joint_measurable p hp
  have hbound ω : aRaw ≤ m ω ∧ m ω ≤ bRaw :=
    highRawDensityMass_mem_Icc _ hp.of_uncurry_left aRaw bRaw haRaw
      (by simp_all)
  have hL : Measurable (Function.uncurry fun ω z =>
      ENNReal.ofReal (highSampleLikelihood n a V (p ω) (F ω) z)) :=
    ENNReal.measurable_ofReal.comp (highSampleLikelihood_joint_measurable n a V p F hp hF)
  let _ := Kernel.isSFiniteKernel_withDensity_of_isFiniteKernel
    (f := fun ω z => ENNReal.ofReal (highSampleLikelihood n a V (p ω) (F ω) z))
    (Kernel.const Ω (highSampleReference d n)) fun _ _ => ENNReal.ofReal_ne_top
  change (ν.withDensity fun ω => ENNReal.ofReal (m ω ^ n / massPowerNormalizer ν m n)).compProd
    ((Kernel.const Ω (highSampleReference d n)).withDensity
      _) = _
  rw [Measure.withDensity_compProd_withDensity
     (by fun_prop) hL,
    Measure.compProd_const]
  congr 1
  funext z
  rw [← ENNReal.ofReal_mul (div_nonneg (pow_nonneg (by grind) n) (massPowerNormalizer_pos ν m hm n aRaw bRaw haRaw hbound).le)]
  grind [highSampleLikelihood_mass_cancellation]
end

section
variable {Ω : Type*} [MeasurableSpace Ω]

end

section
variable {J : Type*} [Fintype J] [LinearOrder J]

/-- The actual countable reference component consisting of appended shapes. -/
def historyMarkedTerminalReferenceRaw (dependent : J → J → Prop)
    (Δ : ℕ) (j : J) [MeasurableSpace E] (π : Measure E) :
    Measure (HistoryMarked dependent E) :=
  Measure.sum fun g => ENNReal.ofReal (historyShapeReferenceWeight dependent Δ (historyShapeAppend dependent j g)) •
    Measure.map (Sigma.mk (historyShapeAppend dependent j g))
      (Measure.pi fun _ => π)

/-- Exact source rho factor for the actual marked append, derived from both finite mark and shape laws. -/
theorem historyMarkedReferenceRaw_append (dependent hsymm Δ) (j : J) [MeasurableSpace E] [StandardBorelSpace E]
    (π) [IsProbabilityMeasure π] :
    ENNReal.ofReal (historyReferenceRho Δ) •
      Measure.map (historyMarkedAppend dependent hsymm j (E := E))
        ((historyMarkedReferenceRaw dependent Δ π).prod π) =
      historyMarkedTerminalReferenceRaw dependent Δ j π := by
  unfold historyMarkedReferenceRaw historyMarkedTerminalReferenceRaw
  have historyMeasure_smul_sum (μ : (HistoryShape fun a b => ¬dependent a b) → Measure (HistoryMarked dependent E)) : (ENNReal.ofReal (historyReferenceRho Δ)) • Measure.sum μ = Measure.sum (fun i => (ENNReal.ofReal (historyReferenceRho Δ)) • μ i) := by
    ext s hs
    simp [Measure.sum_apply _ hs]
    exact ENNReal.tsum_mul_left.symm
  rw [Measure.prod_sum_left, Measure.map_sum (historyMarkedAppend_measurable dependent hsymm j).aemeasurable, historyMeasure_smul_sum]
  congr 1
  funext g
  rw [Measure.prod_smul_left, Measure.map_smul, smul_smul,
    (by
      let f : (Fin _ → E) × E → HistoryMarked dependent E :=
        fun p => historyMarkedAppend dependent hsymm j (⟨g, p.1⟩, p.2)
      have hm := by
        simpa using
          Measure.map_prod_map (Measure.pi fun _ : Fin (historyShapeLength dependent g) => π) π (historyMarked_measurable_mk dependent g) measurable_id
      rw [hm, Measure.map_map (historyMarkedAppend_measurable dependent hsymm j)
        ((historyMarked_measurable_mk dependent g).prodMap measurable_id)]
      let m := fun p : (Fin _ → E) × E =>
        historyCanonicalMarkAppendEquiv dependent hsymm j g (p.2, p.1)
      have hp : MeasurePreserving m _
          _ :=
        (((measurePreserving_piCongrLeft (fun _ => π) _).comp
            (historyFiniteMarkAppendEquiv_preserving _ π))).comp Measure.measurePreserving_swap
      change Measure.map ((fun marks =>
        (⟨historyShapeAppend dependent j g, marks⟩ : HistoryMarked dependent E)) ∘ m) _ = _
      rw [← Measure.map_map (historyMarked_measurable_mk dependent _) hp.measurable, hp.map_eq] : Measure.map (historyMarkedAppend dependent hsymm j (E := E))
      ((Measure.map (Sigma.mk g) (Measure.pi fun _ => π)).prod π) =
      Measure.map (Sigma.mk (historyShapeAppend dependent j g))
        (Measure.pi fun _ => π)), (by grind [historyShapeReferenceWeight, historyShapeLength_append] : historyShapeReferenceWeight dependent Δ (historyShapeAppend dependent j g) =
      historyReferenceRho Δ * historyShapeReferenceWeight dependent Δ g),
    ENNReal.ofReal_mul (historyReferenceRho_pos Δ).le]
  exact (historyMarkedAppend_measurable dependent hsymm j).aemeasurable

/-- Shapes with a true appended maximal label, including all of their marks. -/
def historyMarkedTerminalSet (dependent : J → J → Prop) (j : J) :
    Set (HistoryMarked dependent E) := {h | h.1 ∈ Set.range (historyShapeAppend dependent j)}

theorem historyMarkedTerminalSet_measurable (dependent : J → J → Prop) (j)
     [MeasurableSpace E] : MeasurableSet (historyMarkedTerminalSet dependent j (E := E)) := by
  rw [MeasurableSpace.measurableSet_iInf]
  intro g
  change MeasurableSet {marks : Fin _ → E |
    g ∈ Set.range _}
  simp

/-- The append component is exactly the actual reference measure restricted to appended shapes. -/
theorem historyMarkedTerminalReferenceRaw_eq_restrict (dependent)
    (hrefl : ∀ j, dependent j j) (hsymm : ∀ ⦃i j⦄, dependent i j → dependent j i)
    (Δ) (j : J) [MeasurableSpace E] (π : Measure E) :
    historyMarkedTerminalReferenceRaw dependent Δ j π =
      (historyMarkedReferenceRaw dependent Δ π).restrict (historyMarkedTerminalSet dependent j) := by
  classical
  let G := Set.range (historyShapeAppend dependent j)
  let μ := fun g =>
    ENNReal.ofReal (historyShapeReferenceWeight dependent Δ g) •
      Measure.map (fun marks =>
        (⟨g, marks⟩ : HistoryMarked dependent E)) (Measure.pi fun _ => π)
  have hr : ∀ g, (μ g).restrict (historyMarkedTerminalSet dependent j) =
      if g ∈ G then μ g else 0 := by
    intro g
    rw [Measure.restrict_smul, Measure.restrict_map (historyMarked_measurable_mk dependent g)
      (historyMarkedTerminalSet_measurable dependent j)]
    have hp : (fun marks : Fin (historyShapeLength dependent g) → E =>
        (⟨g, marks⟩ : HistoryMarked dependent E)) ⁻¹' historyMarkedTerminalSet dependent j =
        if g ∈ G then Set.univ else ∅ := by
      grind [historyMarkedTerminalSet]
    rw [hp]
    by_cases hg : g ∈ G <;> simp [hg, μ]
  change _ = (Measure.sum μ).restrict _
  rw [Measure.restrict_sum _ (historyMarkedTerminalSet_measurable dependent j)]
  simp_rw [hr]
  rw [(by
    classical
    ext s hs
    simp [Measure.sum_apply _ hs]
    calc
      _ = ∑' i, if i ∈ G then μ i s else 0 := by
        congr with i
        split_ifs <;> rfl
      _ = _ := by simpa [Set.indicator_apply] using (tsum_subtype G _).symm : Measure.sum (fun i => if i ∈ G then μ i else 0) = Measure.sum (fun i : G => μ i.val))]
  let e := Equiv.ofInjective _
    (historyShapeAppend_injective dependent hrefl hsymm j)
  exact Measure.sum_comp_equiv e fun g => μ g.val

end

section
variable {J : Type*} [Fintype J] [LinearOrder J]

/-- Every genuine maximal deletion is the old canonical density of an actual append inverse. -/
theorem historyMarkedDensity_deleted_bounds (dependent : J → J → Prop)
    (hrefl : ∀ j, dependent j j) (hsymm : ∀ ⦃i j⦄, dependent i j → dependent j i)
    (Δ) (hlabels : ∀ j, (dependentLabelFinset dependent j).card ≤ Δ)
    (ρ t B) (hρ : 0 < ρ) (ht : 0 ≤ t) (hB : 0 ≤ B)
     [MeasurableSpace E] (a) (ha : ∀ e, |a e| ≤ B)
    (hsmall : t * B / ρ ≤ 1 / (2 + 8 * (Δ : ℝ) ^ 2))
    (g) (marks : Fin _ → E)
    (x : WordHeapPiece g.out dependent) (hx : x ∈ historyMaximalPieces Finset.univ) :
    (1 / 2) ^ Fintype.card J ≤
      historyScaledUpperDensity (historyMarkedPieceWeight dependent a ⟨g, marks⟩) ρ (Finset.univ.erase x) t ∧
      historyScaledUpperDensity (historyMarkedPieceWeight dependent a ⟨g, marks⟩) ρ (Finset.univ.erase x) t ≤
        (3 / 2) ^ Fintype.card J := by
  classical
  generalize hj : wordHeapLabel x = j
  obtain ⟨old, rfl⟩ := (historyShape_terminal_iff_maximal dependent hsymm j g).2 (by tauto)
  rw [wordHeap_maximal_label_injective hrefl hsymm Finset.univ hx
      (historyCanonicalAppendedPiece_maximal dependent hsymm j old)
      (by simp_all)]
  let p := historyCanonicalMarkAppendEquiv dependent hsymm j old (E := E).symm marks
  rw [← (historyCanonicalMarkAppendEquiv dependent hsymm j old).apply_symm_apply marks, historyCanonicalAppend_density_delete]
  exact historyMarkedDensity_bounds dependent hrefl hsymm Δ hlabels ρ t B hρ ht hB a ha hsmall _

/-- The true finite maximal-deletion expression for the time derivative. -/
def historyMarkedDensityDerivative (dependent : J → J → Prop) (ρ t a) (h : HistoryMarked dependent E) :=
  ρ⁻¹ * ∑ x ∈ historyMaximalPieces Finset.univ,
    historyMarkedPieceWeight dependent a h x *
      historyScaledUpperDensity (historyMarkedPieceWeight dependent a h) ρ (Finset.univ.erase x) t

/-- Differentiability comes from the actual finite upper-set polynomial. -/
theorem historyMarkedDensity_hasDerivAt (dependent : J → J → Prop) (ρ t a) (h : HistoryMarked dependent E) :
    HasDerivAt (fun u => historyMarkedDensity dependent ρ u a h)
      (historyMarkedDensityDerivative dependent ρ t a h) t :=
  historyScaledUpperDensity_hasDerivAt _ ρ Finset.univ t

/-- The derivative bound depends on the finite label set, not the unbounded history length. -/
theorem historyMarkedDensityDerivative_bound (dependent : J → J → Prop)
    (hrefl : ∀ j, dependent j j) (hsymm : ∀ ⦃i j⦄, dependent i j → dependent j i)
    (Δ) (hlabels : ∀ j, (dependentLabelFinset dependent j).card ≤ Δ)
    (ρ t B) (hρ : 0 < ρ) (ht : 0 ≤ t) (hB : 0 ≤ B)
     [MeasurableSpace E] (a) (ha : ∀ e, |a e| ≤ B)
    (hsmall : t * B / ρ ≤ 1 / (2 + 8 * (Δ : ℝ) ^ 2)) (h : HistoryMarked dependent E) :
    |historyMarkedDensityDerivative dependent ρ t a h| ≤
      ρ⁻¹ * Fintype.card J * B * (3 / 2) ^ Fintype.card J := by
  classical
  let S := historyMaximalPieces (Finset.univ : Finset (WordHeapPiece h.1.out dependent))
  let C := (3 / 2 : ℝ) ^ Fintype.card J
  have hC : 0 ≤ C := by positivity
  have hw : ∀ x ∈ S, |historyMarkedPieceWeight dependent a h x *
      historyScaledUpperDensity (historyMarkedPieceWeight dependent a h) ρ (Finset.univ.erase x) t| ≤ B * C := by
    intro x hx
    have hb := historyMarkedDensity_deleted_bounds dependent hrefl hsymm Δ hlabels
      ρ t B hρ ht hB a ha hsmall h.1 h.2 x hx
    have hn :=
      (by positivity : 0 ≤ (1 / 2 : ℝ) ^ Fintype.card J).trans hb.1
    rw [abs_mul, abs_of_nonneg hn]
    exact mul_le_mul (ha _) hb.2 hn hB
  have hc : (S.card : ℝ) ≤ Fintype.card J := by
    exact_mod_cast wordHeap_maximal_card_le_labels hrefl hsymm Finset.univ
  unfold historyMarkedDensityDerivative
  rw [abs_mul, abs_of_pos (inv_pos.2 hρ)]
  calc
    _ ≤ _ :=
      mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.2 hρ.le)
    _ ≤ _ := by
      simpa only [Finset.sum_const, nsmul_eq_mul, mul_assoc] using
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hw) (inv_nonneg.2 hρ.le)
    _ ≤ _ := by
      nlinarith [mul_nonneg hB hC, mul_le_mul_of_nonneg_right hc (mul_nonneg (inv_nonneg.2 hρ.le) (by positivity))]

/-- Actual polynomial measurability on every fixed canonical deletion subset. -/
theorem historyMarkedSubdensity_fiber_measurable (dependent : J → J → Prop) (ρ t)
     [MeasurableSpace E] (a) (ha : Measurable a)
    (g) (S : Finset (WordHeapPiece g.out dependent)) :
    Measurable fun marks : Fin _ → E =>
      historyScaledUpperDensity (historyMarkedPieceWeight dependent a ⟨g, marks⟩) ρ S t := by
  classical
  simp_rw [historyScaledUpperDensity_eq_components, historyComponentWeight]
  change Measurable fun marks : Fin _ → E =>
    ∑ P ∈ historyUpperSets S, (t / ρ) ^ P.card * historyOrderVolume P *
      ∏ x ∈ P, a (marks (Fin.cast (historyShapeLength_out dependent g).symm x.position))
  fun_prop

/-- The actual finite derivative is measurably evaluable under the countable reference law. -/
theorem historyMarkedDensityDerivative_measurable (dependent : J → J → Prop) (ρ t)
     [MeasurableSpace E] (a : E → ℝ) (ha : Measurable a) :
    Measurable (historyMarkedDensityDerivative dependent ρ t a) := by
  classical
  rw [historyMarked_measurable_iff]
  intro g
  unfold historyMarkedDensityDerivative
  change Measurable fun marks =>
    ρ⁻¹ * ∑ x ∈ historyMaximalPieces (Finset.univ : Finset (WordHeapPiece g.out dependent)),
      a _ *
      historyScaledUpperDensity _ ρ _ t
  apply Measurable.const_mul
  apply Finset.measurable_fun_sum _
  intro x hx
  exact (ha.comp (measurable_pi_apply (Fin.cast (historyShapeLength_out dependent g).symm x.position))).mul
    (historyMarkedSubdensity_fiber_measurable dependent ρ t a ha g (Finset.univ.erase x))
end

section
variable {J : Type*} [Fintype J] [LinearOrder J]

/-- The expectation weighted by the actual source history polynomial. -/
def historyMarkedExpectation (dependent : J → J → Prop) (ρ)
     [MeasurableSpace E] (μ : Measure (HistoryMarked dependent E))
    (a) (F : HistoryMarked dependent E → ℝ) (t) :=
  ∫ h, F h * historyMarkedDensity dependent ρ t a h ∂μ

end

section
variable {J : Type*} [Fintype J] [LinearOrder J]

/-- The actual maximal-deletion contribution of one spatial label. -/
def historyMarkedLabelTerm (dependent : J → J → Prop) (ρ t a j) (h : HistoryMarked dependent E) :=
  ∑ x ∈ historyMaximalPieces Finset.univ,
    if wordHeapLabel x = j then historyMarkedPieceWeight dependent a h x *
      historyScaledUpperDensity (historyMarkedPieceWeight dependent a h) ρ (Finset.univ.erase x) t else 0

/-- There is no contribution when the actual shape has no maximal piece of that label. -/
theorem historyMarkedLabelTerm_eq_zero (dependent)
    (hsymm : ∀ ⦃i j⦄, dependent i j → dependent j i) (ρ t a) (j : J) (h : HistoryMarked dependent E)
    (hn : h ∉ historyMarkedTerminalSet dependent j) : historyMarkedLabelTerm dependent ρ t a j h = 0 := by
  classical
  apply Finset.sum_eq_zero
  intro x hx
  have hl : wordHeapLabel x ≠ j := by
    intro he
    apply hn
    exact (historyShape_terminal_iff_maximal dependent hsymm j h.1).2 (by tauto)
  grind

/-- On a genuine append, the unique fresh maximal label has exactly the old deleted density. -/
theorem historyMarkedLabelTerm_append (dependent)
    (hrefl : ∀ j, dependent j j) (hsymm ρ t) [MeasurableSpace E] (a) (j : J)
    (h) (fresh : E) :
    historyMarkedLabelTerm dependent ρ t a j (historyMarkedAppend dependent hsymm j (h, fresh)) =
      a fresh * historyMarkedDensity dependent ρ t a h := by
  classical
  rcases h with ⟨g, marks⟩
  change (∑ y ∈ historyMaximalPieces _,
    if wordHeapLabel y = j then historyMarkedPieceWeight dependent a
      _ y *
      historyScaledUpperDensity (historyMarkedPieceWeight dependent a
        ⟨historyShapeAppend dependent j g, historyCanonicalMarkAppendEquiv dependent hsymm j g _⟩)
        ρ (Finset.univ.erase y) t else 0) = _
  rw [Finset.sum_eq_single (historyCanonicalAppendedPiece dependent hsymm j g)]
  · rw [ite_eq_left (historyCanonicalAppendedPiece_label dependent hsymm j g)]
    exact congrArg₂ _ (congrArg a (historyCanonicalMarkAppendEquiv_fresh dependent hsymm j g fresh marks))
      (historyCanonicalAppend_density_delete dependent hsymm j g fresh marks a ρ t)
  · intro y hy hne
    have hn : wordHeapLabel y ≠ j := by
      intro hj
      apply hne
      exact wordHeap_maximal_label_injective hrefl hsymm Finset.univ hy
        (historyCanonicalAppendedPiece_maximal dependent hsymm j g)
        (hj.trans (historyCanonicalAppendedPiece_label dependent hsymm j g).symm)
    grind
  · intro hn
    exact (hn (historyCanonicalAppendedPiece_maximal dependent hsymm j g)).elim

/-- Every fixed maximal-label contribution is actually measurable. -/
theorem historyMarkedLabelTerm_measurable (dependent : J → J → Prop) (ρ t)
     [MeasurableSpace E] (a : E → ℝ) (ha : Measurable a) (j) :
    Measurable (historyMarkedLabelTerm dependent ρ t a j) := by
  classical
  rw [historyMarked_measurable_iff]
  intro g
  change Measurable fun marks =>
    ∑ x ∈ historyMaximalPieces (Finset.univ : Finset (WordHeapPiece g.out dependent)),
      if wordHeapLabel x = j then
        a (marks (Fin.cast (historyShapeLength_out dependent g).symm x.position)) *
        historyScaledUpperDensity (historyMarkedPieceWeight dependent a ⟨g, marks⟩) ρ _ t else 0
  apply Finset.measurable_fun_sum _
  intro x hx
  split_ifs
  · exact (ha.comp (by fun_prop)).mul
      (historyMarkedSubdensity_fiber_measurable dependent ρ t a ha g (Finset.univ.erase x))
  fun_prop

end

section
variable {J : Type*} [Fintype J] [LinearOrder J]

/-- The actual generator before folding the history into raw fields: append a fresh local mark. -/
def historyMarkedGeneratorExpectation (dependent : J → J → Prop)
    (hsymm ρ t)
     [MeasurableSpace E] (μ : Measure (HistoryMarked dependent E)) (π a) (F : HistoryMarked dependent E → ℝ) :=
  ∑ j, ∫ p : HistoryMarked dependent E × E,
    F (historyMarkedAppend dependent hsymm j p) * a p.2 *
      historyMarkedDensity dependent ρ t a p.1 ∂μ.prod π

/-- The integral of the actual density derivative is exactly the source signed append generator. -/
theorem historyMarkedDensityDerivative_integral_eq_generator (dependent : J → J → Prop)
    (hrefl : ∀ j, dependent j j) (hsymm Δ) (hΔ : 1 ≤ Δ) (hlabels : ∀ j, (dependentLabelFinset dependent j).card ≤ Δ)
    (t B) (ht : 0 ≤ t) (hB : 0 ≤ B) [MeasurableSpace E] [StandardBorelSpace E]
    (π) [IsProbabilityMeasure π] (a) (ha : Measurable a)
    (habound : ∀ e, |a e| ≤ B)
    (hsmall : t * B / historyReferenceRho Δ ≤ 1 / (2 + 8 * Δ ^ 2))
    (F : HistoryMarked dependent E → ℝ) (hF : Measurable F)
    (M) (hM : 0 ≤ M) (hFbound : ∀ h, |F h| ≤ M) :
    ∫ h, F h * historyMarkedDensityDerivative dependent (historyReferenceRho Δ) t a h
      ∂historyMarkedReference dependent Δ π =
      historyMarkedGeneratorExpectation dependent hsymm (historyReferenceRho Δ) t
        (historyMarkedReference dependent Δ π) π a F := by
  let μ := historyMarkedReference dependent Δ π
  let : IsProbabilityMeasure μ := historyMarkedReference_probability dependent hrefl hsymm Δ hΔ hlabels π
  have hp : ∀ h : HistoryMarked dependent E,
      F h * historyMarkedDensityDerivative dependent (historyReferenceRho Δ) t a h =
        (historyReferenceRho Δ)⁻¹ * ∑ j, F h * historyMarkedLabelTerm dependent (historyReferenceRho Δ) t a j h := by
    intro h
    rw [(by
      classical
      unfold historyMarkedDensityDerivative historyMarkedLabelTerm
      rw [Finset.sum_comm]
      simp : historyMarkedDensityDerivative dependent (historyReferenceRho Δ) t a h =
      (historyReferenceRho Δ)⁻¹ * ∑ j, historyMarkedLabelTerm dependent (historyReferenceRho Δ) t a j h)]
    calc
      _ = (historyReferenceRho Δ)⁻¹ *
          (F h * ∑ j, historyMarkedLabelTerm dependent _ t a j h) := by ring
      _ = _ := by rw [Finset.mul_sum]
  simp_rw [hp]
  rw [integral_const_mul, integral_finsetSum Finset.univ fun j _ => (by
    apply Integrable.of_bound (hF.mul (historyMarkedLabelTerm_measurable dependent (historyReferenceRho Δ) t a ha j)).aestronglyMeasurable
      _
    apply Eventually.of_forall
    intro h
    change ‖F h * historyMarkedLabelTerm dependent (historyReferenceRho Δ) t a j h‖ ≤ _
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hFbound h)
      ((by
        classical
        by_cases hn : h ∈ historyMarkedTerminalSet dependent j
        · rcases h with ⟨g, marks⟩
          obtain ⟨old, rfl⟩ := hn
          let p := historyCanonicalMarkAppendEquiv dependent hsymm j old (E := E).symm marks
          rw [← (historyCanonicalMarkAppendEquiv dependent hsymm j old).apply_symm_apply marks]
          change |historyMarkedLabelTerm dependent (historyReferenceRho Δ) t a j
            (historyMarkedAppend dependent hsymm j (⟨old, p.2⟩, p.1))| ≤ _
          rw [historyMarkedLabelTerm_append dependent hrefl hsymm, abs_mul]
          have hb := historyMarkedDensity_bounds dependent hrefl hsymm Δ hlabels (historyReferenceRho Δ) t B (historyReferenceRho_pos Δ) ht hB a habound hsmall ⟨old, p.2⟩
          have hp :=
            (by positivity : 0 ≤ (1 / 2 : ℝ) ^ Fintype.card J).trans hb.1
          rw [abs_of_nonneg hp]
          exact mul_le_mul (habound _) hb.2 hp hB
        · rw [historyMarkedLabelTerm_eq_zero dependent hsymm (historyReferenceRho Δ) t a j h hn, abs_zero]
          positivity))
      (abs_nonneg _) hM)]
  change (historyReferenceRho Δ)⁻¹ *
    ∑ j, ∫ h, F h * historyMarkedLabelTerm dependent _ t a j h
      ∂historyMarkedReference dependent Δ π = _
  have historyMarkedLabelTerm_integral (j) : ∫ h, F h * historyMarkedLabelTerm dependent (historyReferenceRho Δ) t a j h
    ∂historyMarkedReference dependent Δ π =
  historyReferenceRho Δ * ∫ p : HistoryMarked dependent E × E,
    F (historyMarkedAppend dependent hsymm j p) * a p.2 *
      historyMarkedDensity dependent (historyReferenceRho Δ) t a p.1
      ∂(historyMarkedReference dependent Δ π).prod π := by
    let μ := historyMarkedReference dependent Δ π
    let G := fun h =>
      F h * historyMarkedLabelTerm dependent (historyReferenceRho Δ) t a j h
    have hG : Measurable G := hF.mul (historyMarkedLabelTerm_measurable dependent _ t a ha j)
    have he := congrArg (fun ν => ∫ h, G h ∂ν) ((by
      let c := (historyMarkedReferenceRaw dependent Δ π Set.univ)⁻¹
      change ENNReal.ofReal _ •
          Measure.map _ ((c • historyMarkedReferenceRaw dependent Δ π).prod π) =
            (c • historyMarkedReferenceRaw dependent Δ π).restrict _
      rw [Measure.prod_smul_left, Measure.map_smul, Measure.restrict_smul]
      swap
      · exact (historyMarkedAppend_measurable dependent hsymm j).aemeasurable
      rw [smul_smul, mul_comm, ← smul_smul,
        (by grind [historyMarkedReferenceRaw_append, historyMarkedTerminalReferenceRaw_eq_restrict] : ENNReal.ofReal (historyReferenceRho Δ) •
          Measure.map (historyMarkedAppend dependent hsymm j (E := E))
            ((historyMarkedReferenceRaw dependent Δ π).prod π) =
          (historyMarkedReferenceRaw dependent Δ π).restrict (historyMarkedTerminalSet dependent j))] : ENNReal.ofReal (historyReferenceRho Δ) •
      Measure.map (historyMarkedAppend dependent hsymm j (E := E))
        ((historyMarkedReference dependent Δ π).prod π) =
      (historyMarkedReference dependent Δ π).restrict (historyMarkedTerminalSet dependent j)))
    rw [integral_smul_measure, integral_map (historyMarkedAppend_measurable dependent hsymm j).aemeasurable
      hG.aestronglyMeasurable] at he
    have hi : (historyMarkedTerminalSet dependent j).indicator G = G := by
      funext h
      by_cases ht : h ∈ historyMarkedTerminalSet dependent j
      · simp_all
      · simp [G, historyMarkedLabelTerm_eq_zero dependent hsymm _ t a j h ht]
    rw [← integral_indicator (historyMarkedTerminalSet_measurable dependent j), hi, ENNReal.toReal_ofReal (historyReferenceRho_pos Δ).le] at he
    change historyReferenceRho Δ *
        ∫ p : HistoryMarked dependent E × E, G _ ∂μ.prod π =
          ∫ h, G h ∂μ at he
    have hp : ∀ p : HistoryMarked dependent E × E,
        G (historyMarkedAppend dependent hsymm j p) =
          F (historyMarkedAppend dependent hsymm j p) * a p.2 *
            historyMarkedDensity dependent (historyReferenceRho Δ) t a p.1 := by
      intro p
      unfold G
      rw [historyMarkedLabelTerm_append dependent hrefl hsymm]
      ring
    grind
  simp_rw [historyMarkedLabelTerm_integral]
  unfold historyMarkedGeneratorExpectation
  rw [← Finset.mul_sum]
  have hn := ne_of_gt (historyReferenceRho_pos Δ)
  grind

/-- Genuine interior weak evolution of the positive marked-history density law. -/
theorem historyMarkedExpectation_weak_transport (dependent : J → J → Prop)
    (hrefl : ∀ j, dependent j j) (hsymm Δ) (hΔ : 1 ≤ Δ) (hlabels : ∀ j, (dependentLabelFinset dependent j).card ≤ Δ)
    (T B t) (ht : 0 < t) (htT : t < T) (hB : 0 ≤ B)
     [MeasurableSpace E] [StandardBorelSpace E]
    (π) [IsProbabilityMeasure π] (a) (ha : Measurable a)
    (habound : ∀ e, |a e| ≤ B)
    (hsmall : T * B / historyReferenceRho Δ ≤ 1 / (2 + 8 * Δ ^ 2))
    (F : HistoryMarked dependent E → ℝ) (hF : Measurable F)
    (M) (hM : 0 ≤ M) (hFbound : ∀ h, |F h| ≤ M) :
    HasDerivAt (historyMarkedExpectation dependent (historyReferenceRho Δ)
      (historyMarkedReference dependent Δ π) a F)
      (historyMarkedGeneratorExpectation dependent hsymm (historyReferenceRho Δ) t
        (historyMarkedReference dependent Δ π) π a F) t := by
  let := historyMarkedReference_probability dependent hrefl hsymm Δ hΔ hlabels π
  have hs : t * B / historyReferenceRho Δ ≤ 1 / (2 + 8 * Δ ^ 2) :=
    (div_le_div_of_nonneg_right (by gcongr) (historyReferenceRho_pos Δ).le).trans hsmall
  have hd := ((by
    have hρ := (historyReferenceRho_pos Δ)
    let D := (historyReferenceRho Δ)⁻¹ * Fintype.card J * B * (3 / 2 : ℝ) ^ Fintype.card J
    have hs : ∀ u ∈ Ioo 0 T, u * B / (historyReferenceRho Δ) ≤ 1 / (2 + 8 * Δ ^ 2) := fun u hu => (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hu.2.le hB) hρ.le).trans hsmall
    have hbound : ∀ u ∈ Ioo 0 T, ∀ h : HistoryMarked dependent E,
        |F h * historyMarkedDensityDerivative dependent (historyReferenceRho Δ) u a h| ≤ M * D := by
      intro u hu h
      rw [abs_mul]
      exact mul_le_mul (hFbound h)
        (historyMarkedDensityDerivative_bound dependent hrefl hsymm Δ hlabels (historyReferenceRho Δ) u B hρ hu.1.le hB
          a habound (by grind) h) (abs_nonneg _) hM
    have hFM : ∀ u, Measurable fun h => F h * historyMarkedDensity dependent (historyReferenceRho Δ) u a h :=
      fun u => hF.mul (historyMarkedDensity_measurable dependent (historyReferenceRho Δ) u a ha)
    exact hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (bound := fun _ => M * D)
      (Ioo_mem_nhds ht htT) (Eventually.of_forall fun u => (hFM u).aestronglyMeasurable)
      (by
      apply Integrable.of_bound (hFM t).aestronglyMeasurable _
      apply Eventually.of_forall
      intro h
      rw [Real.norm_eq_abs, abs_mul]
      have hb := historyMarkedDensity_bounds dependent hrefl hsymm Δ hlabels (historyReferenceRho Δ) t B hρ ht.le hB
        a habound (by grind) h
      have hn :=
        (by positivity : 0 ≤ (1 / 2 : ℝ) ^ Fintype.card J).trans hb.1
      rw [abs_of_nonneg hn]
      exact mul_le_mul (hFbound h) hb.2 hn hM) ((fun u => hF.mul (historyMarkedDensityDerivative_measurable dependent (historyReferenceRho Δ) u a ha)) t).aestronglyMeasurable
      (Eventually.of_forall fun h u hu => by simpa using by grind)
      (by fun_prop)
      (Eventually.of_forall fun h u _ => (historyMarkedDensity_hasDerivAt dependent (historyReferenceRho Δ) u a h).const_mul _) : Integrable (fun h => F h * historyMarkedDensityDerivative dependent (historyReferenceRho Δ) t a h) (historyMarkedReference dependent Δ π) ∧
    HasDerivAt (historyMarkedExpectation dependent (historyReferenceRho Δ) (historyMarkedReference dependent Δ π) a F)
      (∫ h, F h * historyMarkedDensityDerivative dependent (historyReferenceRho Δ) t a h ∂(historyMarkedReference dependent Δ π)) t)).2
  grind [historyMarkedDensityDerivative_integral_eq_generator]
end

section
variable {J : Type*} [Fintype J] [LinearOrder J]

/-- A source-positive history prior expectation is exactly its actual polynomial integral. -/
theorem historyMarkedPrior_integral_eq_expectation (dependent : J → J → Prop)
    (hrefl : ∀ j, dependent j j) (hsymm : ∀ ⦃i j⦄, dependent i j → dependent j i)
    (Δ) (hlabels : ∀ j, (dependentLabelFinset dependent j).card ≤ Δ)
    (t B) (ht : 0 ≤ t) (hB : 0 ≤ B) [MeasurableSpace E]
    (π a) (ha : Measurable a) (habound : ∀ e, |a e| ≤ B)
    (hsmall : t * B / historyReferenceRho Δ ≤ 1 / (2 + 8 * Δ ^ 2))
    (F : HistoryMarked dependent E → ℝ) :
    ∫ h, F h ∂historyMarkedPrior dependent Δ t π a =
      historyMarkedExpectation dependent (historyReferenceRho Δ) (historyMarkedReference dependent Δ π) a F t := by
  rw [historyMarkedPrior_eq_withDensity dependent Δ t π a ha,
    integral_withDensity_eq_integral_toReal_smul
      (historyMarkedDensity_measurable dependent _ t a ha).ennreal_ofReal
      (by simp) F]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro h
  have hp :=
    (by positivity : 0 ≤ (1 / 2 : ℝ) ^ Fintype.card J).trans (historyMarkedDensity_bounds dependent hrefl hsymm Δ hlabels
    _ t B (historyReferenceRho_pos Δ) ht hB a habound hsmall h).1
  simp [ENNReal.toReal_ofReal hp]
  ring

/-- The signed local append expression evaluated under the actual positive prior. -/
def historyMarkedPriorGenerator (dependent : J → J → Prop)
    (hsymm Δ t)
     [MeasurableSpace E] (π a)
    (F : HistoryMarked dependent E → ℝ) :=
  ∑ j, ∫ p : HistoryMarked dependent E × E,
    F (historyMarkedAppend dependent hsymm j p) * a p.2
      ∂(historyMarkedPrior dependent Δ t π a).prod π

end

section
variable {J : Type*} [Fintype J] [LinearOrder J]

/-- Differentiation of a time-dependent bounded observable under the actual
positive marked-history law. The prior derivative is proved from its genuine
source polynomial and append generator. -/
theorem historyMarkedPrior_observable_product_rule (dependent : J → J → Prop)
    (hrefl : ∀ j, dependent j j) (hsymm Δ) (hΔ : 1 ≤ Δ) (hlabels : ∀ j, (dependentLabelFinset dependent j).card ≤ Δ)
    (T B t) (ht : 0 < t) (htT : t < T) (hB : 0 ≤ B)
     [MeasurableSpace E] [StandardBorelSpace E]
    (π) [IsProbabilityMeasure π] (a) (ha : Measurable a)
    (habound : ∀ e, |a e| ≤ B)
    (hsmall : T * B / historyReferenceRho Δ ≤ 1 / (2 + 8 * Δ ^ 2))
    (G G' : ℝ → HistoryMarked dependent E → ℝ)
    (hGM : ∀ u, Measurable (G u)) (hG'M : ∀ u, Measurable (G' u))
    (M M') (hM : 0 ≤ M) (hM' : 0 ≤ M')
    (hGb : ∀ u ∈ Ioo 0 T, ∀ h, |G u h| ≤ M)
    (hG'b : ∀ u ∈ Ioo 0 T, ∀ h, |G' u h| ≤ M')
    (hGD : ∀ h u, u ∈ Ioo 0 T → HasDerivAt (fun v => G v h) (G' u h) u) :
    HasDerivAt (fun u => ∫ h, G u h ∂historyMarkedPrior dependent Δ u π a)
      (∫ h, G' t h ∂historyMarkedPrior dependent Δ t π a +
        historyMarkedPriorGenerator dependent hsymm Δ t π a (G t)) t := by
  let μ := historyMarkedReference dependent Δ π
  let _ := historyMarkedReference_probability dependent hrefl hsymm Δ hΔ hlabels π
  let ρ := historyReferenceRho Δ
  let C := (3 / 2 : ℝ) ^ Fintype.card J
  let D := ρ⁻¹ * Fintype.card J * B * C
  have hρ := historyReferenceRho_pos Δ
  have hC : 0 ≤ C := by positivity
  have hD : 0 ≤ D := by positivity
  have hs u (hu : u ∈ Ioo 0 T) :=
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hu.2.le hB)
      (by positivity)).trans hsmall
  have hφ u (hu : u ∈ Ioo 0 T) h :
      |historyMarkedDensity dependent ρ u a h| ≤ C := by
    have hb := historyMarkedDensity_bounds dependent hrefl hsymm Δ hlabels ρ u B
      (historyReferenceRho_pos Δ) hu.1.le hB a habound (by grind) h
    have hn : 0 ≤ historyMarkedDensity dependent ρ u a h :=
      (by positivity : 0 ≤ (1 / 2 : ℝ) ^ Fintype.card J).trans hb.1
    grind
  have hφd u (hu : u ∈ Ioo 0 T) h :=
    historyMarkedDensityDerivative_bound dependent hrefl hsymm Δ hlabels ρ u B
      (historyReferenceRho_pos Δ) hu.1.le hB a habound (by grind) h
  let H := fun u h =>
    G u h * historyMarkedDensity dependent ρ u a h
  let H' := fun u h =>
    G' u h * historyMarkedDensity dependent ρ u a h +
      G u h * historyMarkedDensityDerivative dependent ρ u a h
  have hHM u :=
    (hGM u).mul (historyMarkedDensity_measurable dependent ρ u a ha)
  have hH'M u :=
    ((hG'M u).mul (historyMarkedDensity_measurable dependent ρ u a ha)).add
      ((hGM u).mul (historyMarkedDensityDerivative_measurable dependent ρ u a ha))
  have hHb u (hu : u ∈ Ioo 0 T) h : ‖H u h‖ ≤ M * C := by
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (by grind) (hφ u hu h) (abs_nonneg _) hM
  have hH'b u (hu : u ∈ Ioo 0 T) h :
      ‖H' u h‖ ≤ M' * C + M * D := by
    exact (abs_add_le _ _).trans (add_le_add
      (by simpa using mul_le_mul (hG'b u hu h) (hφ u hu h) (abs_nonneg _) hM')
      (by simpa using mul_le_mul (hGb u hu h) (hφd u hu h) (abs_nonneg _) hM))
  have hi : Integrable (H t) μ := Integrable.of_bound (hHM t).aestronglyMeasurable
    _ (Eventually.of_forall (hHb t (by tauto)))
  have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
     (Ioo_mem_nhds ht htT)
    (Eventually.of_forall fun u => (hHM u).aestronglyMeasurable)
    hi (hH'M t).aestronglyMeasurable
    (Eventually.of_forall fun h u hu => hH'b u hu h)
    (by fun_prop)
    (Eventually.of_forall fun h u hu => (hGD h u hu).mul
      (historyMarkedDensity_hasDerivAt dependent ρ u a h))).2
  have hfirst := historyMarkedPrior_integral_eq_expectation dependent hrefl hsymm Δ hlabels
    t B ht.le hB π a ha habound (hs t ⟨ht, htT⟩) (G' t)
  unfold historyMarkedExpectation at hfirst
  have hsecond := historyMarkedDensityDerivative_integral_eq_generator dependent hrefl hsymm Δ hΔ hlabels
    t B ht.le hB π a ha habound (hs t ⟨ht, htT⟩) _ (hGM t) M hM
      (hGb t ⟨ht, htT⟩)
  rw [← (by
    unfold historyMarkedPriorGenerator historyMarkedGeneratorExpectation
    congr with j hj
    have hm : Measurable fun p : HistoryMarked dependent E × E =>
        ENNReal.ofReal _ :=
      (historyMarkedDensity_measurable dependent (historyReferenceRho Δ) t a ha).ennreal_ofReal.comp measurable_fst
    rw [historyMarkedPrior_eq_withDensity dependent Δ t π a ha,
      prod_withDensity_left (historyMarkedDensity_measurable dependent _ t a ha).ennreal_ofReal,
      integral_withDensity_eq_integral_toReal_smul hm
        (by simp)]
    apply integral_congr_ae
    apply Eventually.of_forall
    intro p
    have hp :=
      (by positivity : 0 ≤ (1 / 2 : ℝ) ^ Fintype.card J).trans (historyMarkedDensity_bounds dependent hrefl hsymm Δ hlabels
      _ t B (historyReferenceRho_pos Δ) ht.le hB a habound (hs t ⟨ht, htT⟩) p.1).1
    simp [ENNReal.toReal_ofReal hp]
    ring : historyMarkedPriorGenerator dependent hsymm Δ t π a (G t) =
    historyMarkedGeneratorExpectation dependent hsymm (historyReferenceRho Δ) t
      (historyMarkedReference dependent Δ π) π a (G t))] at hsecond
  have he : ∫ h, H' t h ∂μ =
      ∫ h, G' t h ∂historyMarkedPrior dependent Δ t π a +
        historyMarkedPriorGenerator dependent hsymm Δ t π a (G t) := by
    rw [integral_add (by
    apply Integrable.of_bound ((hG'M t).mul
      (historyMarkedDensity_measurable dependent ρ t a ha)).aestronglyMeasurable _
    exact Eventually.of_forall fun h => by
      rw [Real.norm_eq_abs, Pi.mul_apply, abs_mul]
      exact mul_le_mul (hG'b t ⟨ht, htT⟩ h) (hφ t ⟨ht, htT⟩ h) (abs_nonneg _) hM') (by
    apply Integrable.of_bound ((hGM t).mul
      (historyMarkedDensityDerivative_measurable dependent ρ t a ha)).aestronglyMeasurable _
    exact Eventually.of_forall fun h => by
      rw [Real.norm_eq_abs, Pi.mul_apply, abs_mul]
      exact mul_le_mul (hGb t ⟨ht, htT⟩ h) (hφd t ⟨ht, htT⟩ h) (abs_nonneg _) hM), ← hfirst, hsecond]
  rw [he] at hd
  apply hd.congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds ht htT] with u hu
  exact historyMarkedPrior_integral_eq_expectation dependent hrefl hsymm Δ hlabels
    u B hu.1.le hB π a ha habound (hs u hu) _
end

section
variable {Ω : Type*} [MeasurableSpace Ω]

def highRawSampleVarianceDerivative (n a V)
    (p F : Covariate d → ℝ) (z : (Fin n → Covariate d) × (Fin n → Fin 3)) :=
  (∏ i, p (z.1 i)) * ∑ i, (∏ j ∈ Finset.univ.erase i,
    ternaryMass a (F (z.1 j)) V (z.2 j)) * ternaryVarianceDerivative a (z.2 i)

theorem highRawSampleLikelihood_hasDerivAt_path (n a v η t p F) (z : (Fin n → Covariate d) × (Fin n → Fin 3)) :
    HasDerivAt (fun u => highRawSampleLikelihood n a (v - η ^ 2 * u) p F z)
      (-η ^ 2 * highRawSampleVarianceDerivative n a (v - η ^ 2 * t) p F z) t := by
  have highRawSampleLikelihood_hasDerivAt_variance (V) : HasDerivAt (fun W => highRawSampleLikelihood n a W p F z)
    (highRawSampleVarianceDerivative n a V p F z) V := by
    have ternary_hasDerivAt_variance (f y) : HasDerivAt (fun W => ternaryMass a f W y) (ternaryVarianceDerivative a y) V := by
      fin_cases y
      · change HasDerivAt _
          (1 / (2 * a ^ 2)) V
        exact ((((hasDerivAt_id V).add_const _).sub_const _).div_const
          _).congr_deriv (by ring)
      · change HasDerivAt _ (-1 / a ^ 2) V
        exact ((hasDerivAt_const V _).sub
          (((hasDerivAt_id V).add_const _).div_const _)).congr_deriv (by ring)
      · change HasDerivAt _
          (1 / (2 * a ^ 2)) V
        exact ((((hasDerivAt_id V).add_const _).add_const _).div_const
          _).congr_deriv (by ring)
    simpa [highRawSampleLikelihood, highRawSampleVarianceDerivative, Finset.prod_mul_distrib] using (HasDerivAt.fun_finsetProd (u := Finset.univ)
      fun i _ => ternary_hasDerivAt_variance (F (z.1 i)) (z.2 i)).const_mul
        (∏ i, p (z.1 i))
  simpa [Function.comp_def, mul_comm] using (highRawSampleLikelihood_hasDerivAt_variance _).comp t
    ((hasDerivAt_const t v).sub ((hasDerivAt_id t).const_mul (η ^ 2)))

theorem highRawSampleLikelihood_abs_le (n a V P) (hP : 0 ≤ P)
    (p F) (hp : ∀ x, |p x| ≤ P) (ha : a ≠ 0)
    (hq : ∀ x y, 0 ≤ ternaryMass a (F x) V y)
    (z : (Fin n → Covariate d) × (Fin n → Fin 3)) :
    |highRawSampleLikelihood n a V p F z| ≤ P ^ n := by
  unfold highRawSampleLikelihood
  rw [Finset.abs_prod]
  calc
    _ ≤ ∏ _i : Fin n, P := by
      gcongr with i
      rw [abs_mul, abs_of_nonneg (hq _ _)]
      exact (mul_le_mul (hp _) (ternary_mass_le_one a _ V ha (hq _) _) (by grind) hP).trans_eq (mul_one _)
    _ = _ := by simp

theorem highRawSampleVarianceDerivative_abs_le (n a V P)
    (ha : 0 < a) (hP : 0 ≤ P) (p F)
    (hp : ∀ x, |p x| ≤ P) (hq : ∀ x y, 0 ≤ ternaryMass a (F x) V y)
    (z : (Fin n → Covariate d) × (Fin n → Fin 3)) :
    |highRawSampleVarianceDerivative n a V p F z| ≤ P ^ n * (n / a ^ 2) := by
  have hpp : |∏ i : Fin n, p (z.1 i)| ≤ P ^ n := by
    rw [Finset.abs_prod]
    simpa using Finset.prod_le_prod₀ (by simp)
      fun i (_ : i ∈ Finset.univ) => hp (z.1 i)
  have hqprod i :
      |∏ j ∈ Finset.univ.erase i, ternaryMass a (F (z.1 j)) V (z.2 j)| ≤ 1 := by
    rw [Finset.abs_prod]
    exact Finset.prod_le_one₀ (by simp) fun j _ => by
      rw [abs_of_nonneg (by grind)]
      exact ternary_mass_le_one a _ V ha.ne' (hq _) _
  have hs : |∑ i : Fin n, (∏ j ∈ Finset.univ.erase i,
      ternaryMass a (F (z.1 j)) V (z.2 j)) * ternaryVarianceDerivative a (z.2 i)| ≤
        n / a ^ 2 := by
    calc
      _ ≤ _ :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin n, 1 / a ^ 2 := by
        gcongr with i
        rw [abs_mul]
        exact (mul_le_mul (hqprod i) (ternary_variance_derivative_abs_bound a ha _)
          (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
      _ = _ := by simp [div_eq_mul_inv]
  simpa [highRawSampleVarianceDerivative] using mul_le_mul hpp hs (abs_nonneg _) (pow_nonneg hP n)

theorem highRawSampleVarianceDerivative_joint_measurable (n a V p F) (hp : Measurable (Function.uncurry p))
    (hF : Measurable (Function.uncurry F)) :
    Measurable fun z : Ω × (Fin n → Covariate d) × (Fin n → Fin 3) =>
      highRawSampleVarianceDerivative n a V (p z.1) (F z.1) z.2 := by
  have hx i : Measurable
      fun z : Ω × (Fin n → Covariate d) × (Fin n → Fin 3) => (z.1, z.2.1 i) :=
    by fun_prop
  have hy i : Measurable
      fun z : Ω × (Fin n → Covariate d) × (Fin n → Fin 3) => z.2.2 i :=
    by fun_prop
  exact (Finset.measurable_prod _ (by fun_prop)).mul
    (Finset.measurable_sum _ fun i _ =>
      (Finset.measurable_prod _ fun j _ =>
        (ternaryMass_joint_measurable a V _ hF).comp ((hx j).prodMk (hy j))).mul
      (by fun_prop))
end

end NearlyMinimax
