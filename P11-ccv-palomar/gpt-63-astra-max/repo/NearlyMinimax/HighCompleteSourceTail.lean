module

public import NearlyMinimax.HighUnionFisher
public import NearlyMinimax.HighSourceRawDecomposition

@[expose] public section

noncomputable section
set_option maxHeartbeats 1800000
open MeasureTheory Set

namespace NearlyMinimax

section
/-! All-count response bounds on every actual row of the complete source
family. The density factors may depend on the full spatial carrier and
density atom, and are independent only of the response atom. -/

set_option backward.isDefEq.respectTransparency false

attribute [local instance] Classical.propDecidable

section Packet
variable {Z ι : Type*} [MeasurableSpace Z] [Fintype ι] [DecidableEq ι]
  [MeasurableSpace ι] [MeasurableSingletonClass ι]

variable {n : ℕ} {σ : Measure Z} [IsFiniteMeasure σ] (ad bd : ℝ) (M m r D q : ℕ)
  (hn : 1 ≤ n) (C a V η ρ pPlus : ℝ) (hC : 0 < C) (ha : 0 < a) (hη : 0 ≤ η) (hρ : 0 ≤ ρ)
  (hηρ : η ≤ ρ/2) (hpPlus : 0 ≤ pPlus) {A : Z → ι → ι → ℝ}
  (hA : ∀ γ δ, Measurable (fun ζ => A ζ γ δ))
  (hcost : Integrable (separatedMatrixCost A) σ)
include hn hC ha hη hρ hηρ hpPlus hA hcost

theorem highPacket_reference_all_count_bound
    (hpos : 0 < highPacketMarkMass σ ad bd m r D q C A)
    (reset : Z × HighDensityMarkIndex m r D → Fin n → ℝ)
    (hmReset : ∀ i, Measurable (fun e => reset e i))
    (hReset : ∀ e i, |reset e i| ≤ pPlus)
    (g w : Fin n → ℝ) (φ : Fin n → ι → ℝ) (c : ι → ℝ)
    (hc : ∑ γ, |c γ| ≤ C⁻¹) (hg : ∀ i, |g i| ≤ ρ/2) (hw : ∀ i, |w i| ≤ 1)
    (hφ : ∀ v : ι → ℝ, (∑ γ, |v γ|) ≤ C⁻¹ → ∀ i, |∑ γ, φ i γ*v γ| ≤ 1)
    (hp : ∀ f : ℝ, |f| ≤ ρ → ∀ y, 0 ≤ ternaryMass a f V y) (y : Fin n → Fin 3) :
    |highMarkedResponseAction (highPacketAbsoluteLaw σ ad bd m r D q C A)
      (highPacketActivation σ ad bd m r D q C A) a V η
      (fun e => reset (e.1,e.2.1))
      (fun e => coefficientReset c (highResponseMarkAtom C e.2.2).2
        (highResponseMarkAtom 0 e.2.2).1) g w φ y| ≤
      (pPlus^n*highSeparatedDerivativeBudget a ρ*(n : ℝ)^2*η^2)*
        highPacketMarkMass σ ad bd m r D q C A := responseTensor_reference_all_count_bound hn hC ha hη hρ hηρ hpPlus
    (highPacketMarkWeight_measurable D q C hA)
    (highPacketMarkWeight_integrable ad bd m r D q C hA hcost) hpos
    (fun e i => (hmReset i).comp (measurable_id.prodMk measurable_const))
    (fun ζ e i => hReset (ζ,e) i) hc hg hw hφ hp

theorem finePairPacket_reference_all_count_bound
    (hpos : 0 < finePairPacketMarkMass σ ad bd M q C A)
    (reset : Z × FinePairDensityIndex M → Fin n → ℝ)
    (hmReset : ∀ i, Measurable (fun e => reset e i))
    (hReset : ∀ e i, |reset e i| ≤ pPlus)
    (g w : Fin n → ℝ) (φ : Fin n → ι → ℝ) (c : ι → ℝ)
    (hc : ∑ γ, |c γ| ≤ C⁻¹) (hg : ∀ i, |g i| ≤ ρ/2) (hw : ∀ i, |w i| ≤ 1)
    (hφ : ∀ v : ι → ℝ, (∑ γ, |v γ|) ≤ C⁻¹ → ∀ i, |∑ γ, φ i γ*v γ| ≤ 1)
    (hp : ∀ f : ℝ, |f| ≤ ρ → ∀ y, 0 ≤ ternaryMass a f V y) (y : Fin n → Fin 3) :
    |highMarkedResponseAction (finePairPacketAbsoluteLaw σ ad bd M q C A)
      (finePairPacketActivation σ ad bd M q C A) a V η
      (fun e => reset (e.1,e.2.1))
      (fun e => coefficientReset c (finePairPacketResponseVector M q C e)
        (finePairPacketResponseTime M q e)) g w φ y| ≤
      (pPlus^n*highSeparatedDerivativeBudget a ρ*(n : ℝ)^2*η^2)*
        finePairPacketMarkMass σ ad bd M q C A := responseTensor_reference_all_count_bound hn hC ha hη hρ hηρ hpPlus
    (finePairPacketWeight_measurable hA)
    (finePairPacketWeight_integrable ad bd M q C hA hcost) hpos
    (fun e i => (hmReset i).comp (measurable_id.prodMk measurable_const))
    (fun ζ e i => hReset (ζ,e) i) hc hg hw hφ hp

end Packet

/-- All rows of the actual complete source satisfy the same Taylor cap,
with their own true variation masses. In particular this holds for sample
counts exceeding the exterior selector degree. -/
theorem sourceRow_reference_all_count_bound {n : ℕ}
    {d : ℕ} [NeZero d] {k D M q : ℕ} (hn : 1 ≤ n)
    {ad bd C lam ℓ N μ a V η ρ pPlus : ℝ}
    (hC : 0 < C) (ha : 0 < a) (hη : 0 ≤ η) (hρ : 0 ≤ ρ)
    (hηρ : η ≤ ρ/2) (hpPlus : 0 ≤ pPlus)
    (hpos : ∀ i, 0 < (sourceRowData d k D M q ad bd C lam ℓ N μ).rowMass i)
    {i : SourceRowIndex d D M q ad bd C lam ℓ N μ}
    {reset : SourceRowDensityMark d D M q ad bd C lam ℓ N μ i → Fin n → ℝ}
    (hmReset : ∀ u, Measurable (fun e => reset e u))
    (hReset : ∀ e u, |reset e u| ≤ pPlus)
    {g w : Fin n → ℝ} {φ : Fin n → HighFrameIndex d D → ℝ}
    {c : HighFrameIndex d D → ℝ} (hc : ∑ γ, |c γ| ≤ C⁻¹)
    (hg : ∀ u, |g u| ≤ ρ/2) (hw : ∀ u, |w u| ≤ 1)
    (hφ : ∀ v : HighFrameIndex d D → ℝ, (∑ γ, |v γ|) ≤ C⁻¹ →
      ∀ u, |∑ γ, φ u γ*v γ| ≤ 1)
    (hp : ∀ f : ℝ, |f| ≤ ρ → ∀ y, 0 ≤ ternaryMass a f V y) {y : Fin n → Fin 3} :
    |highMarkedResponseAction ((sourceRowData d k D M q ad bd C lam ℓ N μ).rowLaw i)
      ((sourceRowData d k D M q ad bd C lam ℓ N μ).rowActivation i) a V η
      (fun e => reset (sourceRowDensityProj d D M q ad bd C lam ℓ N μ i e))
      (fun e => coefficientReset c
        ((sourceRowData d k D M q ad bd C lam ℓ N μ).rowVector i e)
        ((sourceRowData d k D M q ad bd C lam ℓ N μ).rowTime i e)) g w φ y| ≤
      (pPlus^n*highSeparatedDerivativeBudget a ρ*(n : ℝ)^2*η^2)*
        (sourceRowData d k D M q ad bd C lam ℓ N μ).rowMass i := by
  cases i with
  | inl p =>
    cases p
    · exact highPacket_reference_all_count_bound (σ := Measure.dirac ()) ad bd D 2 D q hn
        C a V η ρ pPlus hC ha hη hρ hηρ hpPlus
        (A := fun _ => finePairUnitMatrix d D) (fun _ _ => measurable_const) (integrable_const _)
        (hpos (.inl .unit)) reset hmReset hReset g w φ c hc hg hw hφ hp y
    · exact highPacket_reference_all_count_bound (σ := finePairTimeFieldMeasure d 0 ℓ) ad bd D 2 D q hn
        C a V η ρ pPlus hC ha hη hρ hηρ hpPlus
        (A := finePairTimeMatrix d (finePairDistanceMatrix d D))
        (finePairTimeMatrix_measurable d _) (finePairTimeMatrix_cost_integrable d 0 ℓ _)
        (hpos (.inl .coarse)) reset hmReset hReset g w φ c hc hg hw hφ hp y
    · exact finePairPacket_reference_all_count_bound (σ := finePairTimeFieldMeasure d ℓ N) ad bd M q hn
        C a V η ρ pPlus hC ha hη hρ hηρ hpPlus
        (A := finePairTimeMatrix d (finePairDistanceMatrix d D))
        (finePairTimeMatrix_measurable d _) (finePairTimeMatrix_cost_integrable d ℓ N _)
        (hpos (.inl .fine)) reset hmReset hReset g w φ c hc hg hw hφ hp y
  | inr i =>
    cases i with
    | inl _ =>
      exact highPacket_reference_all_count_bound (σ := Measure.dirac ()) ad bd D 1 D q hn
        C a V η ρ pPlus hC ha hη hρ hηρ hpPlus
        (A := fun _ => finePairUnitMatrix d D) (fun _ _ => measurable_const) (integrable_const _)
        (hpos (.inr (.inl ()))) reset hmReset hReset g w φ c hc hg hw hφ hp y
    | inr i =>
      let r := higherBandFamilyTarget i.val
      let T := higherBandFamilyUpper d ℓ N μ i.val
      letI := higherBandCarrierMeasure_finite d r ℓ T i.property.1 i.val.2
      exact highPacket_reference_all_count_bound
        ad bd (higherBandFamilyGuardDegree M i.val) r D q hn C a V η ρ pPlus hC ha hη hρ hηρ hpPlus
        (higherBandCarrierAmplitude_measurable d r D lam i.val.2)
        (higherBandCarrierAmplitude_cost_integrable d r D lam ℓ T i.property.1 i.val.2)
        (hpos (.inr (.inr i))) reset hmReset hReset g w φ c hc hg hw hφ hp y
end

section
/-! The genuine complete-source all-count raw response numerator bound.
Every source row is integrated on its actual positive reference law;
the variance derivative is subtracted exactly once after their union. -/

set_option backward.isDefEq.respectTransparency true

attribute [local instance] Classical.propDecidable
attribute [local irreducible] highUnionSourceDensity highUnionSourceState historyMarkedAppend

def highMarkedLocalScoreNumerator {ι E : Type*} [Fintype ι] [MeasurableSpace E] {n : ℕ}
    (π : Measure E) (activation : E → ℝ) (a V η : ℝ)
    (p : Fin n → ℝ) (pReset : E → Fin n → ℝ) (cReset : E → ι → ℝ)
    (g w : Fin n → ℝ) (φ : Fin n → ι → ℝ) (c : ι → ℝ) (y : Fin n → Fin 3) : ℝ :=
  highMarkedResponseAction π activation a V η pReset cReset g w φ y -
    η^2*(∏ u, p u)*∑ u, (w u)^2*highResponseVarianceTerm a V η g w φ c y u

section Complete
variable {d k D M q n : ℕ} [NeZero d] [NeZero k] [LinearOrder (HighWindowLabels d k)]
  {C : ModelConstants d} (hD : 3 ≤ D) (hq : 1 ≤ q)
  (hM : highCenterResolutionThreshold C ≤ (M : ℝ))
  {Cfr lam ℓ N μ : ℝ} (hCfr : 1 ≤ Cfr) (hℓ : 0 < ℓ) (hℓN : ℓ < N)

local notation "R" => completeSourceRows C k D M q Cfr lam ℓ N μ
include hD hq hM hCfr hℓ hℓN

variable (hn : 1 ≤ n) (j : HighWindowLabels d k)
  (h : HistoryMarked (fun i j => j ∈ @highNeighborLabels d k i)
      (HighUnionMark (SourceRowMark d D M q (C.densityLower+1/(M : ℝ))
        (C.densityUpper-1/(M : ℝ)) Cfr lam ℓ N μ))) {a V η ρ : ℝ} (ha : 0 < a)
  (hη : 0 ≤ η) (hρ : 0 ≤ ρ) (hηρ : η ≤ ρ/2) (x : Fin n → Covariate d) {g w : Fin n → ℝ}
  {φ : Fin n → HighFrameIndex d D → ℝ} (hg : ∀ u, |g u| ≤ ρ/2) (hw : ∀ u, |w u| ≤ 1)
  (hφ : ∀ v : HighFrameIndex d D → ℝ, (∑ γ, |v γ|) ≤ Cfr⁻¹ →
      ∀ u, |∑ γ, φ u γ*v γ| ≤ 1) (hp : ∀ f : ℝ, |f| ≤ ρ → ∀ y, 0 ≤ ternaryMass a f V y)
  (y : Fin n → Fin 3)
include hn ha hη hρ hηρ hg hw hφ hp

theorem completeSourceResponseAction_all_count_bound :
    |highMarkedResponseAction (highUnionLaw R (highCenterMix C))
      (highUnionActivation R (highCenterMix C)) a V η
      (fun e u => highUnionSourceResetDensity C R j h e (x u))
      (highUnionSourceResetCoefficient C R j h) g w φ y| ≤
      (C.densityUpper^n*highSeparatedDerivativeBudget a ρ*(n : ℝ)^2*η^2)*
        highRowTotalMass (R).rowMass := by
  let ad := C.densityLower+1/(M : ℝ)
  let bd := C.densityUpper-1/(M : ℝ)
  let G := completeSourceRows_guards C k D M q hD hq hM Cfr lam ℓ N μ hCfr hℓ hℓN
  have hCf : 0 < Cfr := by linarith
  obtain ⟨had,hadbd⟩ := high_source_interval_numeric C hM
  have hpos := sourceRowMass_positive_actual d k D M q hD hq ad bd had hadbd Cfr hCf
    lam ℓ N μ hℓ hℓN
  letI : StandardBorelSpace (HighUnionMark (SourceRowMark d D M q ad bd Cfr lam ℓ N μ)) :=
    highUnionMark_standardBorel
  let c := (highUnionSourceState C R h).2 j
  have hc : ∑ γ, |c γ| ≤ Cfr⁻¹ := highUnionSourceState_coefficient_ball C R G h j
  let β₀ : HighFrameIndex d D := ⟨fun _ => 0,by simp⟩
  let r₀ : HighResponseMarkIndex (HighFrameIndex d D) q := ((β₀,β₀),(false,false),0)
  let reset : (i : SourceRowIndex d D M q ad bd Cfr lam ℓ N μ) →
      SourceRowDensityMark d D M q ad bd Cfr lam ℓ N μ i → Fin n → ℝ :=
    fun i z u => highUnionSourceResetDensity C R j h
      (Sum.inl ⟨i,sourceRowDensityLift M q ad bd Cfr lam ℓ N μ r₀ i z⟩) (x u)
  have hresetMeas (i) (u) : Measurable (fun z => reset i z u) := (highUnionSourceResetDensity_measurable C R G j h).comp
      (((measurable_inl.comp ((rowSigmaMk_measurable i).comp
        (sourceRowDensityLift_measurable d D M q ad bd Cfr lam ℓ N μ r₀ i))).prodMk measurable_const))
  have hresetBound (i) (z) (u) : |reset i z u| ≤ C.densityUpper :=
    highUnionSourceResetDensity_abs_le C R G _ _
  have hirrel (i) (e : SourceRowMark d D M q ad bd Cfr lam ℓ N μ i) (u) :
      highUnionSourceResetDensity C R j h (Sum.inl ⟨i,e⟩) (x u) =
      reset i (sourceRowDensityProj d D M q ad bd Cfr lam ℓ N μ i e) u := by
    dsimp only [reset]
    unfold highUnionSourceResetDensity highUnionSourceDensity
    change (highUnionSourceState C R _).1 (x u) = (highUnionSourceState C R _).1 (x u)
    rw [highUnionSourceState_append,highUnionSourceState_append]
    change (if x u ∈ highTorusPatch d k j then (R).rowSlope j i e (x u)*_+(R).rowIntercept i e else _) =
      (if x u ∈ highTorusPatch d k j then (R).rowSlope j i
        (sourceRowDensityLift M q ad bd Cfr lam ℓ N μ r₀ i
          (sourceRowDensityProj d D M q ad bd Cfr lam ℓ N μ i e)) (x u)*_+
        (R).rowIntercept i (sourceRowDensityLift M q ad bd Cfr lam ℓ N μ r₀ i
          (sourceRowDensityProj d D M q ad bd Cfr lam ℓ N μ i e)) else _)
    simp only [completeSourceRows]
    rw [sourceRow_density_projection_slope,
      sourceRow_density_projection_intercept]
  let O := fun e => (∏ u, highUnionSourceResetDensity C R j h e (x u))*
    highResponseProduct a V η g w φ (highUnionSourceResetCoefficient C R j h e) y
  have hOb (e) : ‖O e‖ ≤ C.densityUpper^n := by
    have hcReset := highUnionResponseReset_ball R hCf G.vector_ball G.time_interval e hc
    let v := highUnionResponseReset (completeSourceRows C k D M q Cfr lam ℓ N μ) e c
    change |(∏ u, highUnionSourceResetDensity C R j h e (x u))*highResponseProduct a V η g w φ _ y| ≤ _
    rw [abs_mul]
    refine (mul_le_mul (finite_density_product_abs_bound
      (lt_trans zero_lt_one C.one_lt_densityUpper).le
      (fun u => highUnionSourceResetDensity_abs_le C R G e (x u))) ?_
        (abs_nonneg _) (pow_nonneg (lt_trans zero_lt_one C.one_lt_densityUpper).le _)).trans_eq (mul_one _)
    apply highMarkedResponseProduct_abs_le_one a V η ha.ne'
    intro u b
    apply hp _
    have hpv := hφ v hcReset u
    change |g u+η*w u*(∑ γ, φ u γ*v γ)| ≤ ρ
    have hh : |η*w u*(∑ γ, φ u γ*v γ)| ≤ η := by
      rw [abs_mul,abs_mul,abs_of_nonneg hη]
      have ht := mul_le_mul (hw u) hpv (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)
      nlinarith [mul_le_mul_of_nonneg_left ht hη]
    grind
  have he : highMarkedResponseAction (highUnionLaw R (highCenterMix C))
      (highUnionActivation R (highCenterMix C)) a V η
      (fun e u => highUnionSourceResetDensity C R j h e (x u))
      (highUnionSourceResetCoefficient C R j h) g w φ y =
      ∑ i, highMarkedResponseAction ((R).rowLaw i) ((R).rowActivation i) a V η
        (fun e => reset i (sourceRowDensityProj d D M q ad bd Cfr lam ℓ N μ i e))
        (fun e => coefficientReset c ((R).rowVector i e) ((R).rowTime i e)) g w φ y := by
    unfold highMarkedResponseAction
    simp_rw [mul_assoc]
    rw [highUnionSource_bounded_action C G hpos O
      ((Finset.measurable_fun_prod _ (fun u _ =>
        (highUnionSourceResetDensity_measurable C R G j h).comp
          (measurable_id.prodMk measurable_const))).mul
            (highMarkedResponseProduct_measurable a V η
              (highUnionSourceResetCoefficient_measurable C R G j h) g w y)) (L := C.densityUpper^n) hOb]
    apply Finset.sum_congr rfl
    intro i _
    apply integral_congr_ae
    filter_upwards [] with e
    simp only [O,hirrel,highUnionSourceResetCoefficient,highUnionResponseReset,
      highUnionResponseVector,highUnionResponseTime,Sum.elim_inl,c]
  rw [he]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply (Finset.sum_le_sum (fun i _ =>
    sourceRow_reference_all_count_bound hn
      hCf ha hη hρ hηρ (lt_trans zero_lt_one C.one_lt_densityUpper).le hpos (hresetMeas i) (hresetBound i) hc hg hw hφ hp)).trans_eq
  exact (Finset.mul_sum _ _ _).symm

end Complete
end

section
/-! Conversion of the true positive activated complete-source reference
law into the genuine signed atom packets. All spatial/field carriers and
finite response marks remain in their actual signed measures. -/

set_option backward.isDefEq.respectTransparency true

attribute [local instance] Classical.propDecidable

def sourceRowSignedMeasure (d k D M q : ℕ) (a b C lam ℓ N μ : ℝ) :
    (i : SourceRowIndex d D M q a b C lam ℓ N μ) →
      SignedMeasure (SourceRowMark d D M q a b C lam ℓ N μ i)
  | .inl .unit => highPacketSignedMeasure (Measure.dirac ()) a b D 2 D q C
      (fun _ => finePairUnitMatrix d D)
  | .inl .coarse => highPacketSignedMeasure (finePairTimeFieldMeasure d 0 ℓ) a b D 2 D q C
      (finePairTimeMatrix d (finePairDistanceMatrix d D))
  | .inl .fine => finePairPacketSignedMeasure (finePairTimeFieldMeasure d ℓ N) a b M q C
      (finePairTimeMatrix d (finePairDistanceMatrix d D))
  | .inr (.inl _) => highPacketSignedMeasure (Measure.dirac ()) a b D 1 D q C
      (fun _ => finePairUnitMatrix d D)
  | .inr (.inr i) => higherBandSignedRow d (higherBandFamilyTarget i.val)
      (higherBandFamilyGuardDegree M i.val) D q a b C lam ℓ
      (higherBandFamilyUpper d ℓ N μ i.val) i.val.2

/-- The entire canonical source generator is an actual finite sum of
its constructed signed packet integrals, with numerical source guards. -/
theorem completeSourceUnion_signed_action {d k D M q : ℕ} [NeZero d]
    {C : ModelConstants d} (hD : 3 ≤ D) (hq : 1 ≤ q)
    (hM : highCenterResolutionThreshold C ≤ (M : ℝ))
    {Cfr lam ℓ N μ : ℝ} (hCfr : 1 ≤ Cfr) (hℓ : 0 < ℓ) (hℓN : ℓ < N)
    (F : HighUnionMark (SourceRowMark d D M q (C.densityLower+1/(M : ℝ))
      (C.densityUpper-1/(M : ℝ)) Cfr lam ℓ N μ) → ℝ) (hF : Measurable F)
    {L : ℝ} (hFbound : ∀ e, ‖F e‖ ≤ L) :
    let R := completeSourceRows C k D M q Cfr lam ℓ N μ
    (∫ e, highUnionActivation R (highCenterMix C) e*F e ∂highUnionLaw R (highCenterMix C)) =
      ∑ i, ∫ᵛ e, F (Sum.inl ⟨i,e⟩)
        ∂<•sourceRowSignedMeasure d k D M q (C.densityLower+1/(M : ℝ))
          (C.densityUpper-1/(M : ℝ)) Cfr lam ℓ N μ i := by
  dsimp only
  let a := C.densityLower+1/(M : ℝ)
  let b := C.densityUpper-1/(M : ℝ)
  obtain ⟨ha,hab⟩ := @high_source_interval_numeric _ C (M : ℝ) hM
  have hpos := sourceRowMass_positive_actual d k D M q hD hq a b ha hab Cfr
    (by linarith) lam ℓ N μ hℓ hℓN
  rw [highUnionSource_bounded_action C (R := completeSourceRows C k D M q Cfr lam ℓ N μ)
    (completeSourceRows_guards C k D M q hD hq hM Cfr lam ℓ N μ hCfr hℓ hℓN) hpos F hF (L := L) hFbound]
  apply Finset.sum_congr rfl
  intro i _
  let F : SourceRowMark d D M q a b Cfr lam ℓ N μ i → ℝ := fun e => F (Sum.inl ⟨i,e⟩)
  have hF : Measurable F := hF.comp (measurable_inl.comp (rowSigmaMk_measurable i))
  have hFbound : ∀ e, ‖F e‖ ≤ L := fun e => hFbound _
  cases i with
  | inl p =>
    cases p
    · exact @absoluteMarkLaw_signed_action _ _ ((Measure.dirac ()).prod Measure.count)
        (highPacketMarkWeight a b D 2 D q Cfr (fun _ => finePairUnitMatrix d D))
        (highPacketMarkWeight_integrable (σ := Measure.dirac ()) a b D 2 D q Cfr (A := _)
          (fun _ _ => measurable_const) (integrable_const _))
        (@highPacketMarkWeight_measurable _ _ _ _ _ _ _ a b D 2 D q Cfr _ (fun _ _ => measurable_const))
        (hpos (.inl .unit)) F hF L hFbound
    · exact @absoluteMarkLaw_signed_action _ _ ((finePairTimeFieldMeasure d 0 ℓ).prod Measure.count)
        (highPacketMarkWeight a b D 2 D q Cfr (finePairTimeMatrix d (finePairDistanceMatrix d D)))
        (highPacketMarkWeight_integrable (σ := _) a b D 2 D q Cfr (A := _) (finePairTimeMatrix_measurable d _)
          (finePairTimeMatrix_cost_integrable d 0 ℓ _))
        (highPacketMarkWeight_measurable D q Cfr (finePairTimeMatrix_measurable d _))
        (hpos (.inl .coarse)) F hF L hFbound
    · exact absoluteMarkLaw_signed_action
        (finePairPacketWeight_integrable a b M q Cfr (finePairTimeMatrix_measurable d _)
          (finePairTimeMatrix_cost_integrable d ℓ N _))
        (finePairPacketWeight_measurable (finePairTimeMatrix_measurable d _))
        (hpos (.inl .fine)) F hF L hFbound
  | inr i =>
    cases i with
    | inl _ =>
      exact absoluteMarkLaw_signed_action
        (w := highPacketMarkWeight a b D 1 D q Cfr (fun _ => finePairUnitMatrix d D))
        (highPacketMarkWeight_integrable a b D 1 D q Cfr
          (fun _ _ => measurable_const) (integrable_const _))
        (highPacketMarkWeight_measurable D q Cfr (fun _ _ => measurable_const))
        (hpos (.inr (.inl ()))) F hF L hFbound
    | inr i =>
      let r := higherBandFamilyTarget i.val
      let m := higherBandFamilyGuardDegree M i.val
      let T := higherBandFamilyUpper d ℓ N μ i.val
      letI := higherBandCarrierMeasure_finite d r ℓ T i.property.1 i.val.2
      exact absoluteMarkLaw_signed_action
        (highPacketMarkWeight_integrable a b m r D q Cfr
          (higherBandCarrierAmplitude_measurable d r D lam i.val.2)
          (higherBandCarrierAmplitude_cost_integrable d r D lam ℓ T i.property.1 i.val.2))
        (highPacketMarkWeight_measurable D q Cfr
          (higherBandCarrierAmplitude_measurable d r D lam i.val.2))
        (hpos (.inr (.inr i))) F hF L hFbound
end

section
/-! Exact canonical complete-source append action, converted to the
manuscript's genuine ordinary and fine-pair signed first actions. -/

set_option backward.isDefEq.respectTransparency false

attribute [local instance] Classical.propDecidable
attribute [local irreducible] highUnionSourceDensity highUnionSourceState historyMarkedAppend

theorem completeSourceCanonicalAction_eq_signed_first_action
    {d k D M q n : ℕ} [NeZero d] [NeZero k] [LinearOrder (HighWindowLabels d k)]
    {C : ModelConstants d} (hD : 3 ≤ D) (hq : 1 ≤ q)
    (hM : highCenterResolutionThreshold C ≤ (M : ℝ))
    {Cfr lam ℓ N μ : ℝ} (hCfr : 1 ≤ Cfr) (hℓ : 0 < ℓ) (hℓN : ℓ < N)
    {j : HighWindowLabels d k}
    (h : HistoryMarked (fun i j => j ∈ highNeighborLabels i)
      (HighUnionMark (SourceRowMark d D M q (C.densityLower+1/(M : ℝ))
        (C.densityUpper-1/(M : ℝ)) Cfr lam ℓ N μ)))
    {x : Fin n → Covariate d} (hx : ∀ u, x u ∈ highTorusPatch d k j)
    {Φ : (HighFrameIndex d D → ℝ) → ℝ} (hmΦ : Measurable Φ)
    {B : ℝ} (hB : 0 ≤ B) (hΦ : ∀ v : HighFrameIndex d D → ℝ,
      (∑ γ, |v γ|) ≤ Cfr⁻¹ → |Φ v| ≤ B) :
    let R := completeSourceRows C k D M q Cfr lam ℓ N μ
    (∫ e, highUnionActivation R (highCenterMix C) e*
      ((∏ u, highUnionSourceResetDensity C R j h e (x u))*
        Φ (highUnionSourceResetCoefficient C R j h e)) ∂highUnionLaw R (highCenterMix C)) =
      completeSourceSignedFirstAction (C.densityLower+1/(M : ℝ))
        (C.densityUpper-1/(M : ℝ)) lam ℓ N μ M q Cfr
        (fun u => highLocalCoordinates j (x u))
        (fun u => highUnionSourceDensity C R h (x u)) ((highUnionSourceState C R h).2 j) Φ := by
  dsimp only
  let ad := C.densityLower+1/(M : ℝ)
  let bd := C.densityUpper-1/(M : ℝ)
  let R := completeSourceRows C k D M q Cfr lam ℓ N μ
  let G := completeSourceRows_guards C k D M q hD hq hM Cfr lam ℓ N μ hCfr hℓ hℓN
  let c := (highUnionSourceState C R h).2 j
  let p := fun u : Fin n => highUnionSourceDensity C R h (x u)
  let U := fun u : Fin n => highLocalCoordinates j (x u)
  let O := fun e => (∏ u, highUnionSourceResetDensity C R j h e (x u))*
    Φ (highUnionSourceResetCoefficient C R j h e)
  letI : StandardBorelSpace (HighUnionMark (SourceRowMark d D M q ad bd Cfr lam ℓ N μ)) :=
    highUnionMark_standardBorel
  have hmCoef :=
    measurable_pi_iff.mpr (highUnionSourceResetCoefficient_measurable C R G j h)
  have hOb (e) : ‖O e‖ ≤ C.densityUpper^n*B := by
    change |(∏ u, highUnionSourceResetDensity C R j h e (x u))*Φ _| ≤ _
    rw [abs_mul]
    exact mul_le_mul (finite_density_product_abs_bound
      (lt_trans zero_lt_one C.one_lt_densityUpper).le
      (fun u => highUnionSourceResetDensity_abs_le C R G e (x u)))
      (hΦ _ (highUnionResponseReset_ball R (by linarith) G.vector_ball G.time_interval e
        (highUnionSourceState_coefficient_ball C R G h j)))
      (abs_nonneg _) (pow_nonneg (lt_trans zero_lt_one C.one_lt_densityUpper).le n)
  have hreset (i) (e : SourceRowMark d D M q ad bd Cfr lam ℓ N μ i) (u) :
      highUnionSourceResetDensity C R j h (Sum.inl ⟨i,e⟩) (x u) =
      R.rowSlope j i e (x u)*p u+R.rowIntercept i e := by
    unfold highUnionSourceResetDensity highUnionSourceDensity
    rw [highUnionSourceState_append]
    change (if x u ∈ highTorusPatch d k j then R.rowSlope j i e (x u)*_+R.rowIntercept i e else _) = _
    rw [if_pos (hx u)]
    dsimp only [p]
    unfold highUnionSourceDensity
    rfl
  have hO (i) (e : SourceRowMark d D M q ad bd Cfr lam ℓ N μ i) :
      O (Sum.inl ⟨i,e⟩) = (∏ u, (R.rowSlope j i e (x u)*p u+R.rowIntercept i e))*
        Φ (coefficientReset c (R.rowVector i e) (R.rowTime i e)) := by
    simp only [O,hreset,highUnionSourceResetCoefficient,highUnionResponseReset,
      highUnionResponseVector,highUnionResponseTime,Sum.elim_inl,c]
  rw [completeSourceUnion_signed_action hD hq hM hCfr hℓ hℓN O
    ((Finset.measurable_fun_prod _ (fun u _ =>
      (highUnionSourceResetDensity_measurable C R G j h).comp
        (measurable_id.prodMk measurable_const))).mul (hmΦ.comp hmCoef)) hOb]
  change (∑ i : SourceRowIndex d D M q ad bd Cfr lam ℓ N μ,
      ∫ᵛ e, O (Sum.inl ⟨i,e⟩) ∂<•sourceRowSignedMeasure d k D M q ad bd Cfr lam ℓ N μ i) =
    completeSourceSignedFirstAction ad bd lam ℓ N μ M q Cfr U p c Φ
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
  have hunit : (∫ᵛ e, O (Sum.inl ⟨Sum.inl FinePairRowTag.unit,e⟩)
      ∂<•sourceRowSignedMeasure d k D M q ad bd Cfr lam ℓ N μ (.inl .unit)) =
      finePairUnitFirstAction ad bd D q Cfr p c Φ := by
    unfold finePairUnitFirstAction sourceRowSignedMeasure
    congr 1
    funext e
    rw [hO]
    apply congrArg (fun t => t*Φ (coefficientReset c (highResponseMarkAtom Cfr e.2.2).2
      (highResponseMarkAtom Cfr e.2.2).1))
    dsimp only
    apply Finset.prod_congr rfl
    intro u _
    simp only [R,completeSourceRows,sourceRowData,sourceRowComponent,highUnionRowRestrict,
      finePairRowData,finePairRowSlope,finePairRowIntercept,highPacketSlope,highPacketIntercept,
      highPacketObservable,localDensityReset]
    ring
  have hcoarse : (∫ᵛ e, O (Sum.inl ⟨Sum.inl FinePairRowTag.coarse,e⟩)
      ∂<•sourceRowSignedMeasure d k D M q ad bd Cfr lam ℓ N μ (.inl .coarse)) =
      finePairCoarseFirstAction ad bd ℓ D q Cfr U p c Φ := by
    unfold finePairCoarseFirstAction sourceRowSignedMeasure
    congr 1
    funext e
    rw [hO]
    apply congrArg (fun t => t*Φ (coefficientReset c (highResponseMarkAtom Cfr e.2.2).2
      (highResponseMarkAtom Cfr e.2.2).1))
    dsimp only
    apply Finset.prod_congr rfl
    intro u _
    simp only [R,completeSourceRows,sourceRowData,sourceRowComponent,highUnionRowRestrict,
      finePairRowData,finePairRowSlope,finePairRowIntercept,highPacketSlope,highPacketIntercept,
      highPacketObservable,localDensityReset,U]
    ring
  have hfine : (∫ᵛ e, O (Sum.inl ⟨Sum.inl FinePairRowTag.fine,e⟩)
      ∂<•sourceRowSignedMeasure d k D M q ad bd Cfr lam ℓ N μ (.inl .fine)) =
      finePairFineFirstAction ad bd ℓ N M q Cfr U p c Φ := by
    unfold finePairFineFirstAction sourceRowSignedMeasure
    congr 1
    funext e
    rw [hO]
    apply congrArg (fun t => t*Φ (coefficientReset c (highResponseMarkAtom Cfr e.2.2).2
      (highResponseMarkAtom Cfr e.2.2).1))
    dsimp only
    apply Finset.prod_congr rfl
    intro u _
    simp only [R,completeSourceRows,sourceRowData,sourceRowComponent,highUnionRowRestrict,
      finePairRowData,finePairRowSlope,finePairRowIntercept,finePairPacketSlope,finePairPacketIntercept,
      finePairPacketObservable,finePairDensityReset,U]
    ring
  have hsingle : (∫ᵛ e, O (Sum.inl ⟨Sum.inr (Sum.inl ()),e⟩)
      ∂<•sourceRowSignedMeasure d k D M q ad bd Cfr lam ℓ N μ (.inr (.inl ()))) =
      singletonFirstAction ad bd q Cfr p c Φ := by
    unfold singletonFirstAction sourceRowSignedMeasure
    congr 1
    funext e
    rw [hO]
    apply congrArg (fun t => t*Φ (coefficientReset c (highResponseMarkAtom Cfr e.2.2).2
      (highResponseMarkAtom Cfr e.2.2).1))
    dsimp only
    apply Finset.prod_congr rfl
    intro u _
    simp only [R,completeSourceRows,sourceRowData,sourceRowComponent,singletonRowData,
      highPacketSlope,highPacketIntercept,highPacketObservable,localDensityReset]
    ring
  have hhigher (i : HigherBandFamilyIndex d D M q ad bd Cfr lam ℓ N μ) :
      (∫ᵛ e, O (Sum.inl ⟨Sum.inr (Sum.inr i),e⟩)
        ∂<•sourceRowSignedMeasure d k D M q ad bd Cfr lam ℓ N μ (.inr (.inr i))) =
      higherBandFirstAction ad bd lam ℓ (higherBandFamilyUpper d ℓ N μ i.val)
        (higherBandFamilyTarget i.val) (higherBandFamilyGuardDegree M i.val) q Cfr i.val.2 U p c Φ := by
    unfold higherBandFirstAction sourceRowSignedMeasure
    congr 1
    funext e
    rw [hO]
    apply congrArg (fun t => t*Φ (coefficientReset c (highResponseMarkAtom Cfr e.2.2).2
      (highResponseMarkAtom Cfr e.2.2).1))
    dsimp only
    apply Finset.prod_congr rfl
    intro u _
    simp only [R,completeSourceRows,sourceRowData,sourceRowComponent,higherBandFamilyComponent,
      higherBandRowData,highPacketSlope,highPacketIntercept,highPacketObservable,localDensityReset,U]
    ring
  have htags : (Finset.univ : Finset FinePairRowTag) = {.unit,.coarse,.fine} := by decide
  simp only [htags]
  simp [hunit,hcoarse,hfine,hsingle,hhigher,Fintype.sum_unique,
    completeSourceSignedFirstAction,finePairThreeRowFirstAction,add_assoc]
end

section
/-! Exact equality of the actual canonical likelihood numerator and the
complete signed-row numerator used in the count decomposition. -/

set_option backward.isDefEq.respectTransparency true

attribute [local irreducible] highUnionSourceDensity highUnionSourceState historyMarkedAppend

section
variable {d k D M q n : ℕ} [NeZero d] [NeZero k] [LinearOrder (HighWindowLabels d k)]
    {C : ModelConstants d} (hD : 3 ≤ D) (hq : 1 ≤ q)
    (hM : highCenterResolutionThreshold C ≤ (M : ℝ))
    {Cfr lam ℓ N μ : ℝ} (hCfr : 1 ≤ Cfr) (hℓ : 0 < ℓ) (hℓN : ℓ < N)
    {j : HighWindowLabels d k}
    {h : HistoryMarked (fun i j => j ∈ @highNeighborLabels d k i)
      (HighUnionMark (SourceRowMark d D M q (C.densityLower+1/(M : ℝ))
        (C.densityUpper-1/(M : ℝ)) Cfr lam ℓ N μ))}
    {x : Fin n → Covariate d} (hx : ∀ u, x u ∈ highTorusPatch d k j)
    {a V η : ℝ} (ha : a ≠ 0) {g w : Fin n → ℝ}

local notation "R" => completeSourceRows C k D M q Cfr lam ℓ N μ
local notation "U" => fun u : Fin n => highLocalCoordinates j (x u)

variable (hp : ∀ v : HighFrameIndex d D → ℝ, (∑ γ, |v γ|) ≤ Cfr⁻¹ → ∀ u b,
    0 ≤ ternaryMass a (coefficientRegression η g w (fun u : Fin n => highLocalFrameFeature (D := D) j (x u)) v u) V b)
include hD hq hM hCfr hℓ hℓN hx ha hp

variable {y : Fin n → Fin 3}

theorem completeSourceResponseAction_eq_signed_first_action :
    highMarkedResponseAction (highUnionLaw R (highCenterMix C))
      (highUnionActivation R (highCenterMix C)) a V η
      (fun e u => highUnionSourceResetDensity C R j h e (x u))
      (highUnionSourceResetCoefficient C R j h) g w (fun u : Fin n => highLocalFrameFeature (D := D) j (x u)) y =
      completeSourceSignedFirstAction (C.densityLower+1/(M : ℝ))
        (C.densityUpper-1/(M : ℝ)) lam ℓ N μ M q Cfr U
        (fun u => highUnionSourceDensity C R h (x u)) ((highUnionSourceState C R h).2 j)
        (fun v => highResponseProduct a V η g w (fun u : Fin n => highLocalFrameFeature (D := D) j (x u)) v y) := by
  have hbΦ (v : HighFrameIndex d D → ℝ) (hv : ∑ γ, |v γ| ≤ Cfr⁻¹) :=
    highMarkedResponseProduct_abs_le_one a V η ha (hp v hv) y
  have he := completeSourceCanonicalAction_eq_signed_first_action hD hq hM
    hCfr hℓ hℓN h hx
      (highMarkedResponseProduct_measurable a V η
        (fun γ => measurable_pi_apply γ) g w y) (by norm_num) hbΦ
  apply Eq.trans _ he
  unfold highMarkedResponseAction
  grind

end
end

section
/-! The all-count numerator cap for the actual periodic source field.
Frame and amplitude thresholds are fixed before the grid, selector orders,
history, and extension domain. No field/profile/cap premise remains. -/

set_option backward.isDefEq.respectTransparency true

attribute [local instance] Classical.propDecidable
attribute [local irreducible] highUnionSourceDensity highUnionSourceState historyMarkedAppend

theorem completeSourceNumerator_original_field_bound {d : ℕ} [NeZero d]
    {C : ModelConstants d} (Q : LowSmoothnessTernaryConstants C) :
    ∃ Cfr0 η0 : ℝ, 1 ≤ Cfr0 ∧ 0 < η0 ∧
      ∀ k D M q n : ℕ, ∀ (_ : NeZero k), ∀ (_ : LinearOrder (HighWindowLabels d k)),
      4 ≤ k → 3 ≤ D → 1 ≤ q → 1 ≤ n →
      highCenterResolutionThreshold C ≤ (M : ℝ) →
      ∀ Cfr lam ℓ N μ cf : ℝ, Cfr0 ≤ Cfr → 0 < ℓ → ℓ < N → 0 ≤ cf →
      cf*(k : ℝ)^(-C.smoothness) ≤ η0 →
      ∀ V : ℝ, |V-Q.v| ≤ Q.ρ →
      ∀ j : HighWindowLabels d k,
      ∀ h : HistoryMarked (fun i j => j ∈ highNeighborLabels i)
        (HighUnionMark (SourceRowMark d D M q (C.densityLower+1/(M : ℝ))
          (C.densityUpper-1/(M : ℝ)) Cfr lam ℓ N μ)),
      ∀ x : Fin n → Covariate d, ∀ y : Fin n → Fin 3,
      let R := completeSourceRows C k D M q Cfr lam ℓ N μ
      let η := cf*(k : ℝ)^(-C.smoothness)
      let c := (highUnionSourceState C R h).2
      |highMarkedLocalScoreNumerator (highUnionLaw R (highCenterMix C))
        (highUnionActivation R (highCenterMix C)) Q.a V η
        (fun u => highUnionSourceDensity C R h (x u))
        (fun e u => highUnionSourceResetDensity C R j h e (x u))
        (highUnionSourceResetCoefficient C R j h)
        (fun u => highLocalFieldWithout η c j (x u))
        (fun u => highPeriodicTensor j (x u))
        (fun u => highLocalFrameFeature j (x u)) (c j) y| ≤
        (highSeparatedScoreExponentialConstant Q.a Q.ρ C.densityUpper 1 1)^n*
          η^2*(highRowTotalMass R.rowMass+1) := by
  obtain ⟨Cfr0,hfr0,hfield⟩ := highFrameField_original_model_bounds C
  let η0 := Q.ρ/(2*((2 : ℝ)^d+1))
  refine ⟨Cfr0,η0,hfr0,div_pos Q.ρ_pos (by positivity),?_⟩
  intro k D M q n hk0 horder hk hD hq hn hM Cfr lam ℓ N μ cf hfr hℓ hℓN hcf hη V hV j h x y
  letI := hk0
  letI := horder
  let R := completeSourceRows C k D M q Cfr lam ℓ N μ
  let G := completeSourceRows_guards C k D M q hD hq hM Cfr lam ℓ N μ (hfr0.trans hfr) hℓ hℓN
  let c := (highUnionSourceState C R h).2
  let η := cf*(k : ℝ)^(-C.smoothness)
  let g := fun u : Fin n => highLocalFieldWithout η c j (x u)
  let w := fun u : Fin n => highPeriodicTensor j (x u)
  let φ : Fin n → HighFrameIndex d D → ℝ := fun u => highLocalFrameFeature j (x u)
  have hηn : 0 ≤ η := by positivity
  have hamp : ((2 : ℝ)^d+1)*η ≤ Q.ρ/2 := by
    have ht := (le_div_iff₀ (by positivity : 0 < 2*((2 : ℝ)^d+1))).mp hη
    nlinarith
  have hηρ : η ≤ Q.ρ/2 := by nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) d]
  have hP (l) : frameCoefficientL1 (highFramePolynomial (c l)) ≤ Cfr0⁻¹ := by
    apply (highFramePolynomial_coefficientL1_le _).trans
    exact (highUnionSourceState_coefficient_ball C R G h l).trans
      ((inv_le_inv₀ (by linarith : 0 < Cfr) (by linarith : 0 < Cfr0)).mpr hfr)
  have hF := (hfield k hk0 hk cf hcf (fun l => highFramePolynomial (c l)) hP).1
  have hw (u) : |w u| ≤ 1 := by
    rw [abs_of_nonneg (highPeriodicTensor_nonneg j (x u))]
    exact highPeriodicTensor_le_one (by omega)
  have hφ (v : HighFrameIndex d D → ℝ) (hv : ∑ γ, |v γ| ≤ Cfr⁻¹) (u) :=
    highLocalFrameFeature_ball_abs_le_one k j (x u) (hfr0.trans hfr) v hv
  have hg (u) : |g u| ≤ Q.ρ/2 := by
    have hh : |η*w u*(∑ γ, φ u γ*c j γ)| ≤ η := by
      rw [abs_mul,abs_mul,abs_of_nonneg hηn]
      have ht := mul_le_mul (hw u) (hφ (c j) (highUnionSourceState_coefficient_ball C R G h j) u) (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)
      nlinarith [mul_le_mul_of_nonneg_left ht hηn]
    have hd := highFrameField_local_decomposition hk η c j (x u)
    grind
  have hp := fun f hf z => Q.c_pos.le.trans ((Q.legal f V hf hV).2.2.1 z)
  let G := completeSourceRows_guards C k D M q hD hq hM Cfr lam ℓ N μ (hfr0.trans hfr) hℓ hℓN
  let c := (highUnionSourceState C R h).2 j
  let B := highRowTotalMass (R).rowMass
  have hpCurrent (u) (b) : 0 ≤ ternaryMass Q.a (coefficientRegression η g w φ c u) V b := by
    apply hp _
    have hv := hφ c (highUnionSourceState_coefficient_ball C R G h j) u
    change |g u+η*w u*(∑ γ, φ u γ*c γ)| ≤ Q.ρ
    have hh : |η*w u*(∑ γ, φ u γ*c γ)| ≤ η := by
      rw [abs_mul,abs_mul,abs_of_nonneg hηn]
      nlinarith [mul_le_mul_of_nonneg_left
        (mul_le_mul (hw u) hv (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)) hηn]
    grind
  have hIncoming (u) : |highUnionSourceDensity C R h (x u)| ≤ C.densityUpper := by
    have hi := highUnionSourceDensity_coarse_interval C R G h (x u)
    rw [abs_of_nonneg (C.densityLower_pos.le.trans hi.1)]
    order
  have haction := completeSourceResponseAction_all_count_bound hD hq hM
    (hfr0.trans hfr) hℓ hℓN hn j h Q.a_pos hηn Q.ρ_pos.le hηρ x hg hw hφ hp y
  have hcorrection := high_response_variance_correction_abs_bound hn
    Q.a_pos (lt_trans zero_lt_one C.one_lt_densityUpper).le
    hw hIncoming hpCurrent y
  have hraw : |highMarkedLocalScoreNumerator (highUnionLaw R (highCenterMix C))
      (highUnionActivation R (highCenterMix C)) Q.a V η
      (fun u => highUnionSourceDensity C R h (x u))
      (fun e u => highUnionSourceResetDensity C R j h e (x u))
      (highUnionSourceResetCoefficient C R j h) g w φ c y| ≤
      C.densityUpper^n*(highSeparatedDerivativeBudget Q.a Q.ρ*B+1/Q.a^2)*(n : ℝ)^2*η^2 := by
    unfold highMarkedLocalScoreNumerator
    grind
  apply hraw.trans
  simpa only [mul_one,div_one] using highSeparated_score_budget_absorb hn Q.a Q.ρ C.densityUpper
    1 1 (lt_trans zero_lt_one C.one_lt_densityUpper).le (by norm_num) (by norm_num) G.total_positive.le
end

section
/-! Genuine spatial and factorial large-count bounds for the complete
canonical source. The raw uniform cap is proved from actual packet total
variation, and all response/spatial integrations are derived here. -/

set_option backward.isDefEq.respectTransparency false

attribute [local instance] Classical.propDecidable

theorem fullSpatialPatchDesign_real_univ (d n : ℕ) :
    (fullSpatialPatchDesign d n).real univ = (2 : ℝ)^(d*n) := by
  simp only [fullSpatialPatchDesign, measureReal_def, Measure.pi_univ,
    Measure.restrict_apply_univ, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, ENNReal.toReal_pow]
  change (volume.real (spatialPatchBox d))^n = _
  rw [spatialPatchBox_real_volume, pow_mul]
end

section
/-! Large-count factorial energy of the genuine canonical complete source
in the original periodic-frame field. All source field guards are derived;
the fixed tail constant precedes degree, count, history and spatial grid. -/

set_option backward.isDefEq.respectTransparency false

attribute [local instance] Classical.propDecidable
attribute [local irreducible] highUnionSourceDensity highUnionSourceState historyMarkedAppend

theorem crude_raw_square_energy_pointwise {d n : ℕ} {Chi η B : ℝ}
    (hChi : 0 ≤ Chi) (hB : 0 ≤ B)
    (R : (Fin n → Covariate d) → (Fin n → Fin 3) → ℝ)
    (hcap : ∀ x y, |R x y| ≤ Chi^n*η^2*(B+1)) (x : Fin n → Covariate d) :
    selectedRawSquareEnergy R x ≤ (3*Chi^2)^n*η^4*(B+1)^2 := by
  have hp (y) : R x y ^ 2 ≤ Chi^(2*n)*η^4*(B+1)^2 := by
    have hh := (sq_le_sq₀ (abs_nonneg _) (by positivity : 0 ≤ Chi^n*η^2*(B+1))).mpr (hcap x y)
    simp only [sq_abs] at hh
    convert hh using 1 <;> (try rw [mul_pow,mul_pow,←pow_mul]) <;> ring
  have he : selectedRawSquareEnergy R x = ∑ y : Fin n → Fin 3, R x y ^ 2 := by
    unfold selectedRawSquareEnergy
    apply Finset.sum_congr (by ext y; simp)
    simp
  apply Eq.trans_le he
  apply LE.le.trans_eq (Finset.sum_le_sum (fun y _ => hp y))
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
    Nat.cast_pow, Nat.cast_ofNat, nsmul_eq_mul, mul_pow, ←pow_mul]
  ring

section Marked
variable {d k D : ℕ} {I : Type*} [Fintype I] {E : I → Type*}
  [∀ i, MeasurableSpace (E i)] [∀ i, StandardBorelSpace (E i)]
  [NeZero k] [LinearOrder (HighWindowLabels d k)]

def highUnionSourceMarkedNumerator (C : ModelConstants d) (R : HighUnionRowData d k D I E)
    {n : ℕ} (a V η : ℝ) (j : HighWindowLabels d k)
    (h : HistoryMarked (fun i j => j ∈ @highNeighborLabels d k i) (HighUnionMark E))
    (x : Fin n → Covariate d) (y : Fin n → Fin 3) : ℝ :=
  highMarkedSampleNumerator n (highUnionLaw R (highCenterMix C))
    (highUnionActivation R (highCenterMix C)) a V η
    (highUnionSourceDensity C R h) (highUnionSourceResetDensity C R j h)
    (highUnionSourceResetCoefficient C R j h)
    (highLocalFieldWithout η (highUnionSourceState C R h).2 j)
    (highPeriodicTensor j) (fun x => highLocalFrameFeature j x)
    ((highUnionSourceState C R h).2 j) x y

end Marked
end

section
/-! Primitive local response guards derived uniformly from the actual
periodic frame and canonical source. Constants are fixed before the grid,
selector orders, history and sample configuration. -/

set_option backward.isDefEq.respectTransparency false

attribute [local instance] Classical.propDecidable
attribute [local irreducible] highUnionSourceDensity highUnionSourceState historyMarkedAppend

structure HighFrameOriginalLocalGuards (d k D : ℕ) [NeZero k] (Cfr eta rho : ℝ)
    (c : HighWindowLabels d k → HighFrameIndex d D → ℝ) : Prop where
  amplitude_nonneg : 0 ≤ eta
  amplitude_half : eta ≤ rho/2
  coefficient_ball : ∀ j, (∑ γ, |c j γ|) ≤ Cfr⁻¹
  weight_abs : ∀ j x, |@highPeriodicTensor d k j x| ≤ 1
  without_abs : ∀ j x, |highLocalFieldWithout eta c j x| ≤ rho/2
  profile_abs : ∀ j (v : HighFrameIndex d D → ℝ), (∑ γ, |v γ|) ≤ Cfr⁻¹ →
    ∀ x, |∑ γ, @highLocalFrameFeature _ _ k j x γ*v γ| ≤ 1
  regression_abs : ∀ j (v : HighFrameIndex d D → ℝ), (∑ γ, |v γ|) ≤ Cfr⁻¹ →
    ∀ x, |highLocalFieldWithout eta c j x + eta*highPeriodicTensor j x*
      (∑ γ, highLocalFrameFeature j x γ*v γ)| ≤ rho

variable {d : ℕ}

theorem highFrame_original_local_guards {C : ModelConstants d}
    (Q : LowSmoothnessTernaryConstants C) :
    ∃ Cfr0 eta0 : ℝ, 1 ≤ Cfr0 ∧ 0 < eta0 ∧
      ∀ k D : ℕ, ∀ (_ : NeZero k), 4 ≤ k → ∀ Cfr cf : ℝ,
      Cfr0 ≤ Cfr → 0 ≤ cf → cf*(k : ℝ)^(-C.smoothness) ≤ eta0 →
      ∀ c : HighWindowLabels d k → HighFrameIndex d D → ℝ,
      (∀ j, (∑ γ, |c j γ|) ≤ Cfr⁻¹) →
      HighFrameOriginalLocalGuards d k D Cfr (cf*(k : ℝ)^(-C.smoothness)) Q.ρ c := by
  obtain ⟨Cfr0,hfr0,hfield⟩ := highFrameField_original_model_bounds C
  refine ⟨Cfr0,Q.ρ/(2*((2 : ℝ)^d+1)),hfr0,div_pos Q.ρ_pos (by positivity),?_⟩
  intro k D hk0 hk Cfr cf hfr hcf heta c hc
  letI := hk0
  let eta := cf*(k : ℝ)^(-C.smoothness)
  have hen : 0 ≤ eta := by positivity
  have hamp : ((2 : ℝ)^d+1)*eta ≤ Q.ρ/2 := by
    have ht := (le_div_iff₀ (by positivity : 0 < 2*((2 : ℝ)^d+1))).mp heta
    linarith
  have hehalf : eta ≤ Q.ρ/2 := by nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) d]
  have hP (j) : frameCoefficientL1 (highFramePolynomial (c j)) ≤ Cfr0⁻¹ := by
    apply (highFramePolynomial_coefficientL1_le _).trans
    exact (hc j).trans ((inv_le_inv₀ (by linarith : 0 < Cfr) (by linarith : 0 < Cfr0)).mpr hfr)
  have hw (j) (x) : |@highPeriodicTensor d k j x| ≤ 1 := by
    rw [abs_of_nonneg (highPeriodicTensor_nonneg j x)]
    exact highPeriodicTensor_le_one (by omega)
  have hprof (j) (v : HighFrameIndex d D → ℝ) (hv : ∑ γ, |v γ| ≤ Cfr⁻¹) (x) :=
    highLocalFrameFeature_ball_abs_le_one k j x (hfr0.trans hfr) v hv
  have hterm (j) (v : HighFrameIndex d D → ℝ) (hv : ∑ γ, |v γ| ≤ Cfr⁻¹) (x) :
      |eta*highPeriodicTensor j x*(∑ γ, @highLocalFrameFeature _ _ k j x γ*v γ)| ≤ eta := by
    rw [abs_mul,abs_mul,abs_of_nonneg hen]
    have ht := mul_le_mul (hw j x) (hprof j v hv x) (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)
    nlinarith
  have hg (j) (x) : |highLocalFieldWithout eta c j x| ≤ Q.ρ/2 := by
    have he : highLocalFieldWithout eta c j x =
        highFrameField d k eta (fun l => highFramePolynomial (c l)) x -
          eta*highPeriodicTensor j x*(∑ γ, highLocalFrameFeature j x γ*c j γ) := by
      linarith [highFrameField_local_decomposition hk eta c j x]
    rw [he]
    exact (abs_sub _ _).trans ((add_le_add ((hfield k hk0 hk cf hcf (fun j => highFramePolynomial (c j)) hP).1 x) (hterm j (c j) (hc j) x)).trans
      (by linarith))
  refine ⟨hen,hehalf,hc,hw,hg,hprof,?_⟩
  intro j v hv x
  exact (abs_add_le _ _).trans (by linarith only [hg j x,hterm j v hv x,hehalf])

theorem completeSource_original_local_guards [NeZero d]
    {C : ModelConstants d} (Q : LowSmoothnessTernaryConstants C) :
    ∃ Cfr0 eta0 : ℝ, 1 ≤ Cfr0 ∧ 0 < eta0 ∧
      ∀ k D M q : ℕ, ∀ (_ : NeZero k), ∀ (_ : LinearOrder (HighWindowLabels d k)),
      4 ≤ k → 3 ≤ D → 1 ≤ q → highCenterResolutionThreshold C ≤ (M : ℝ) →
      ∀ Cfr lam ell N mu cf : ℝ, Cfr0 ≤ Cfr → 0 < ell → ell < N → 0 ≤ cf →
      cf*(k : ℝ)^(-C.smoothness) ≤ eta0 →
      ∀ h : HistoryMarked (fun i j => j ∈ highNeighborLabels i)
        (HighUnionMark (SourceRowMark d D M q (C.densityLower+1/(M : ℝ))
          (C.densityUpper-1/(M : ℝ)) Cfr lam ell N mu)),
      let R := completeSourceRows C k D M q Cfr lam ell N mu
      HighFrameOriginalLocalGuards d k D Cfr (cf*(k : ℝ)^(-C.smoothness)) Q.ρ
        (highUnionSourceState C R h).2 := by
  obtain ⟨Cfr0,eta0,hfr0,heta0,hguards⟩ := highFrame_original_local_guards Q
  refine ⟨Cfr0,eta0,hfr0,heta0,?_⟩
  intro k D M q hk0 horder hk hD hq hM Cfr lam ell N mu cf hfr hell hellN hcf heta h
  letI := hk0
  letI := horder
  let R := completeSourceRows C k D M q Cfr lam ell N mu
  exact hguards k D hk0 hk Cfr cf hfr hcf heta (highUnionSourceState C R h).2
    (highUnionSourceState_coefficient_ball C R
      (completeSourceRows_guards C k D M q hD hq hM Cfr lam ell N mu
        (hfr0.trans hfr) hell hellN) h)

theorem HighFrameOriginalLocalGuards.ternary_floor {k D : ℕ}
    [NeZero k] {C : ModelConstants d} (Q : LowSmoothnessTernaryConstants C)
    {Cfr eta V : ℝ} {c : HighWindowLabels d k → HighFrameIndex d D → ℝ}
    (H : HighFrameOriginalLocalGuards d k D Cfr eta Q.ρ c)
    (hV : |V-Q.v| ≤ Q.ρ) (j : HighWindowLabels d k)
    (v : HighFrameIndex d D → ℝ) (hv : ∑ γ, |v γ| ≤ Cfr⁻¹)
    (x : Covariate d) (y : Fin 3) :
    Q.c ≤ highMarkedResponseMass Q.a V eta (highLocalFieldWithout eta c j)
      (highPeriodicTensor j) (fun x => highLocalFrameFeature j x) v x y := (Q.legal _ V (H.regression_abs j v hv x) hV).2.2.1 y
end

end NearlyMinimax
