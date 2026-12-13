module

public import NearlyMinimax.FinePairRowSource

@[expose] public section

noncomputable section
set_option maxHeartbeats 1200000
open MeasureTheory Set
set_option backward.isDefEq.respectTransparency false

namespace NearlyMinimax

/-! Activity bounds derived from the actual separated cardinal row
measures and finite density/response atom weights. -/

section
variable (d r m D q : ℕ) (hr : 2 ≤ r) (lam L T : ℝ)

def higherBandInterpolationCap : ℝ :=
  2 * (r : ℝ) * (1024 * |lam| * (d : ℝ)^2)^(r-1) * T^2 * (1+Real.log T)^(r-2)

def ordinaryDensityActivityBase (a b : ℝ) : ℝ :=
  Real.exp (1 + exteriorTau ((a+b)/(b-a))) * |b / densityMargin a b 0|

def higherBandRowActivityCap (a b C lam T : ℝ) : ℝ :=
  (ordinaryDensityActivityBase a b)^r * (D : ℝ)^r *
    Real.exp ((m : ℝ) * exteriorTau ((a+b)/(b-a))) *
    (∑ h : Fin (2*q+2), |responseWeight h|) * (2*C^2) * higherBandInterpolationCap d r lam T

include hr in
/-- The bound on the actual activation mass follows from actual atom
variation and genuine positive separated-representation cost. -/
theorem higherBandRowMass_le_activityCap (hD : 1 ≤ D)
    {a b : ℝ} (ha : 0 < a) (hab : a < b) {C lam L T : ℝ}
    (hT : 1 ≤ T) (hLT : L ≤ T) (fine : Bool) :
    higherBandRowMass d r m D q a b C lam L T fine ≤ higherBandRowActivityCap d r m D q a b C lam T := by
  letI := higherBandCarrierMeasure_finite d r L T hT fine
  rw [higherBandRowMass_eq_variation d r m D q a b C lam L hT fine]
  have h := highPacketSignedMeasure_exponential_cost
    a b ha hab m r q (by omega) hD C
    (higherBandCarrierAmplitude_measurable d r D lam fine)
    (higherBandCarrierAmplitude_cost_integrable d r D lam L T hT fine)
  apply h.trans
  change _ ≤ _ * higherBandInterpolationCap d r lam T
  apply mul_le_mul_of_nonneg_left
  · cases fine
    · have hb : 0 ≤ (r : ℝ) * (1024 * |lam| * (d : ℝ)^2)^(r-1) * T^2 * (1+Real.log T)^(r-2) := by
        bound
      exact (cardinal_separated_cost_integral_le (d := d) (D := D) hr lam hT).trans (by dsimp [higherBandInterpolationCap]; nlinarith)
    · exact cardinal_band_cost_integral_le hr lam hT hLT
  positivity

/-! The actual finite family of nonzero legal higher-target ordinary
rows. Zero signed rows are omitted, as in the manuscript. -/

def higherBandTargetScale (N μ : ℝ) : ℝ :=
  N * (μ * (1 + Real.log N))^(((r : ℝ)-2)/(d : ℝ))

end

section
variable (d : ℕ) {D : ℕ} (ℓ N μ : ℝ) (M : ℕ) (i : Fin (D-2) × Bool)

def higherBandFamilyTarget : ℕ := i.1.val + 3
def higherBandFamilyGuardDegree : ℕ :=
  if i.2 then M else D
def higherBandFamilyUpper : ℝ :=
  if i.2 then higherBandTargetScale d (higherBandFamilyTarget i) N μ
  else min ℓ (higherBandTargetScale d (higherBandFamilyTarget i) N μ)

end

section
variable (d D M q : ℕ) (a b C lam ℓ N μ : ℝ)

def HigherBandFamilySelected (i : Fin (D-2) × Bool) : Prop :=
  1 ≤ higherBandFamilyUpper d ℓ N μ i ∧
  (i.2 = true → ℓ < higherBandTargetScale d (higherBandFamilyTarget i) N μ) ∧
  higherBandFamilyTarget i ≤ higherBandFamilyGuardDegree M i ∧
  0 < higherBandRowMass d (higherBandFamilyTarget i) (higherBandFamilyGuardDegree M i) D q
    a b C lam ℓ (higherBandFamilyUpper d ℓ N μ i) i.2

abbrev HigherBandFamilyIndex :=
  {i : Fin (D-2) × Bool // HigherBandFamilySelected d D M q a b C lam ℓ N μ i}

end

instance higherBandFamilyIndex_fintype (d D M q : ℕ) (a b C lam ℓ N μ : ℝ) :
    Fintype (HigherBandFamilyIndex d D M q a b C lam ℓ N μ) := by
  classical
  infer_instance

instance higherBandFamilyIndex_measurable (d D M q : ℕ) (a b C lam ℓ N μ : ℝ) :
    MeasurableSpace (HigherBandFamilyIndex d D M q a b C lam ℓ N μ) := ⊤

def HigherBandFamilyMark (d D M q : ℕ) (a b C lam ℓ N μ : ℝ)
    (i : HigherBandFamilyIndex d D M q a b C lam ℓ N μ) : Type :=
  HigherBandRowMark d (higherBandFamilyTarget i.val) (higherBandFamilyGuardDegree M i.val) D q i.val.2

instance higherBandFamilyMark_measurable (d D M q : ℕ) (a b C lam ℓ N μ : ℝ)
    (i : HigherBandFamilyIndex d D M q a b C lam ℓ N μ) :
    MeasurableSpace (HigherBandFamilyMark d D M q a b C lam ℓ N μ i) := by
  dsimp [HigherBandFamilyMark]
  infer_instance

instance higherBandFamilyMark_standardBorel (d D M q : ℕ) (a b C lam ℓ N μ : ℝ)
    (i : HigherBandFamilyIndex d D M q a b C lam ℓ N μ) :
    StandardBorelSpace (HigherBandFamilyMark d D M q a b C lam ℓ N μ i) := by
  letI : StandardBorelSpace (HigherBandCarrier d (higherBandFamilyTarget i.val) i.val.2) :=
    higherBandCarrier_standardBorel _ _ _
  letI : StandardBorelSpace (HighPacketMarkIndex (HighFrameIndex d D)
      (higherBandFamilyGuardDegree M i.val) (higherBandFamilyTarget i.val) D q) := by infer_instance
  dsimp [HigherBandFamilyMark, higherBandFamilyMark_measurable]
  infer_instance

def higherBandFamilyComponent {d : ℕ} (k : ℕ) {D M q : ℕ} {a b C lam ℓ N μ : ℝ}
    (i : HigherBandFamilyIndex d D M q a b C lam ℓ N μ) :
    HighUnionRowData d k D Unit (fun _ => HigherBandFamilyMark d D M q a b C lam ℓ N μ i) :=
  higherBandRowData d k (higherBandFamilyTarget i.val) (higherBandFamilyGuardDegree M i.val) D q
    a b C lam ℓ (higherBandFamilyUpper d ℓ N μ i.val) i.val.2

def higherBandFamilyData (d k D M q : ℕ) (a b C lam ℓ N μ : ℝ) :
    HighUnionRowData d k D (HigherBandFamilyIndex d D M q a b C lam ℓ N μ)
      (HigherBandFamilyMark d D M q a b C lam ℓ N μ) where
  rowLaw := fun i => (higherBandFamilyComponent k i).rowLaw ()
  rowMass := fun i => (higherBandFamilyComponent k i).rowMass ()
  rowActivation := fun i => (higherBandFamilyComponent k i).rowActivation ()
  rowIntercept := fun i => (higherBandFamilyComponent k i).rowIntercept ()
  rowSlope := fun j i => (higherBandFamilyComponent k i).rowSlope j ()
  rowVector := fun i => (higherBandFamilyComponent k i).rowVector ()
  rowTime := fun i => (higherBandFamilyComponent k i).rowTime ()

section
variable (d r m k D M q : ℕ) (a b C lam ℓ N μ : ℝ)
  (i : HigherBandFamilyIndex d D M q a b C lam ℓ N μ)

theorem higherBandFamily_target_bounds :
    3 ≤ higherBandFamilyTarget i.val ∧ higherBandFamilyTarget i.val ≤ D := by
  dsimp [higherBandFamilyTarget]
  omega

theorem higherBandFamily_mass_positive :
    0 < (higherBandFamilyData d k D M q a b C lam ℓ N μ).rowMass i := i.property.2.2.2

variable {r}

theorem higherBand_zero_mass_signed_zero {L T : ℝ}
    (hT : 1 ≤ T) {fine : Bool} (hz : higherBandRowMass d r m D q a b C lam L T fine = 0) :
    higherBandSignedRow d r m D q a b C lam L T fine = 0 := by
  letI := higherBandCarrierMeasure_finite d r L T hT fine
  rw [higherBandRowMass_eq_variation d r m D q a b C lam L hT fine] at hz
  have hi := highPacketMarkWeight_integrable a b m r D q C
    (higherBandCarrierAmplitude_measurable d r D lam fine)
    (higherBandCarrierAmplitude_cost_integrable d r D lam L T hT fine)
  have hv : (higherBandSignedRow d r m D q a b C lam L T fine).variation univ ≠ ⊤ := by
    rw [higherBandSignedRow, highPacketSignedMeasure, Measure.variation_withDensityᵥ hi,
        withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact ne_of_lt hi.hasFiniteIntegral
  exact VectorMeasure.variation_eq_zero.mp ((Measure.measure_univ_eq_zero).mp
    ((ENNReal.toReal_eq_zero_iff _).mp hz |>.resolve_right hv))

/-! The source singleton ordinary row with its genuine one-point spatial
representation and finite density/response atoms. -/

abbrev SingletonRowMark := Unit × HighPacketMarkIndex (HighFrameIndex d D) D 1 D q

def singletonRowMass : ℝ :=
  highPacketMarkMass (Measure.dirac ()) a b D 1 D q C (fun _ => finePairUnitMatrix d D)

end

def singletonRowData (d k D q : ℕ) (a b C : ℝ) :
    HighUnionRowData d k D Unit (fun _ => SingletonRowMark d D q) where
  rowLaw := fun _ => highPacketAbsoluteLaw (Measure.dirac ()) a b D 1 D q C (fun _ => finePairUnitMatrix d D)
  rowMass := fun _ => singletonRowMass d D q a b C
  rowActivation := fun _ => highPacketActivation (Measure.dirac ()) a b D 1 D q C (fun _ => finePairUnitMatrix d D)
  rowIntercept := fun _ => highPacketIntercept a b D 1 D q
  rowSlope := fun _ _ e _ => highPacketSlope a b D D q (fun _ _ => 1) e
  rowVector := fun _ e => (highResponseMarkAtom C e.2.2).2
  rowTime := fun _ e => (highResponseMarkAtom 0 e.2.2).1

section
variable (d k D q : ℕ) (hD : 1 ≤ D) (hq : 1 ≤ q) {a b : ℝ} (ha : 0 < a) (hab : a < b)
  {C : ℝ} (hC : 0 < C)
include hq ha hab hC

theorem singletonRowMass_positive :
    0 < singletonRowMass d D q a b C := by
  rw [singletonRowMass, highPacketMarkMass_eq_variation
      (A := fun _ => finePairUnitMatrix d D) (fun _ _ => measurable_const) (integrable_const _),
    highPacketSignedMeasure_totalVariation a b C
      (A := fun _ => finePairUnitMatrix d D) (fun _ _ => measurable_const) (integrable_const _)]
  simp only [separatedMatrixCost, integral_dirac]
  rw [densityPacketWeight_variation a b ha hab D 1 D (by norm_num)]
  have hp : densityPacketPrefactor a b 1 ≠ 0 := by
    simp only [densityPacketPrefactor, Nat.factorial_one, Nat.cast_one, one_pow, one_div, inv_one, pow_one, one_mul]
    exact div_ne_zero (ha.trans hab).ne' (densityMargin_zero_ne ha hab)
  have hr :=
    lt_of_lt_of_le zero_lt_one (response_absolute_cost_ge_one hq)
  have hA := finePairUnitMatrix_l1_pos d D
  refine mul_pos (mul_pos (mul_pos
    (mul_pos (mul_pos (abs_pos.mpr hp) (Real.cosh_pos _)) (pow_pos ?_ _)) hr)
      (mul_pos (by norm_num) (pow_pos hC _))) hA
  bound

theorem singletonRow_probability :
    IsProbabilityMeasure ((singletonRowData d k D q a b C).rowLaw ()) :=
  highPacketAbsoluteLaw_probability
    (fun _ _ => measurable_const) (integrable_const _) (singletonRowMass_positive d D q hq ha hab hC)

omit hq hC
include hD

end

/-! The complete finite source row family: singleton, three genuine pair
rows, and all selected ordinary higher-target coarse/fine bands. -/

def highUnionRowRestrict {d k D : ℕ} {I : Type*} {E : I → Type*} [∀ i, MeasurableSpace (E i)]
    (R : HighUnionRowData d k D I E) (i : I) : HighUnionRowData d k D Unit (fun _ => E i) where
  rowLaw := fun _ => R.rowLaw i
  rowMass := fun _ => R.rowMass i
  rowActivation := fun _ => R.rowActivation i
  rowIntercept := fun _ => R.rowIntercept i
  rowSlope := fun j _ => R.rowSlope j i
  rowVector := fun _ => R.rowVector i
  rowTime := fun _ => R.rowTime i

abbrev SourceRowIndex (d D M q : ℕ) (a b C lam ℓ N μ : ℝ) :=
  FinePairRowTag ⊕ (Unit ⊕ HigherBandFamilyIndex d D M q a b C lam ℓ N μ)

def SourceRowMark (d D M q : ℕ) (a b C lam ℓ N μ : ℝ) :
    SourceRowIndex d D M q a b C lam ℓ N μ → Type
  | .inl p => FinePairRowMark d D M q p
  | .inr (.inl _) => SingletonRowMark d D q
  | .inr (.inr i) => HigherBandFamilyMark d D M q a b C lam ℓ N μ i

instance sourceRowMark_measurable (d D M q : ℕ) (a b C lam ℓ N μ : ℝ)
    (i : SourceRowIndex d D M q a b C lam ℓ N μ) : MeasurableSpace (SourceRowMark d D M q a b C lam ℓ N μ i) := by
  cases i with
  | inl p => exact finePairRowMark_measurable d D M q p
  | inr i => cases i <;> dsimp [SourceRowMark] <;> infer_instance

instance sourceRowMark_standardBorel (d D M q : ℕ) (a b C lam ℓ N μ : ℝ)
    (i : SourceRowIndex d D M q a b C lam ℓ N μ) : StandardBorelSpace (SourceRowMark d D M q a b C lam ℓ N μ i) := by
  cases i with
  | inl p => exact finePairRowMark_standardBorel d D M q p
  | inr i => cases i <;> dsimp [SourceRowMark, sourceRowMark_measurable] <;> infer_instance

def sourceRowComponent (d k D M q : ℕ) (a b C lam ℓ N μ : ℝ) :
    (i : SourceRowIndex d D M q a b C lam ℓ N μ) →
      HighUnionRowData d k D Unit (fun _ => SourceRowMark d D M q a b C lam ℓ N μ i)
  | .inl p => highUnionRowRestrict (finePairRowData d k D M q a b C ℓ N) p
  | .inr (.inl _) => singletonRowData d k D q a b C
  | .inr (.inr i) => higherBandFamilyComponent k i

def sourceRowData (d k D M q : ℕ) (a b C lam ℓ N μ : ℝ) :
    HighUnionRowData d k D (SourceRowIndex d D M q a b C lam ℓ N μ)
      (SourceRowMark d D M q a b C lam ℓ N μ) where
  rowLaw := fun i => (sourceRowComponent d k D M q a b C lam ℓ N μ i).rowLaw ()
  rowMass := fun i => (sourceRowComponent d k D M q a b C lam ℓ N μ i).rowMass ()
  rowActivation := fun i => (sourceRowComponent d k D M q a b C lam ℓ N μ i).rowActivation ()
  rowIntercept := fun i => (sourceRowComponent d k D M q a b C lam ℓ N μ i).rowIntercept ()
  rowSlope := fun j i => (sourceRowComponent d k D M q a b C lam ℓ N μ i).rowSlope j ()
  rowVector := fun i => (sourceRowComponent d k D M q a b C lam ℓ N μ i).rowVector ()
  rowTime := fun i => (sourceRowComponent d k D M q a b C lam ℓ N μ i).rowTime ()

section
variable {d k D M q : ℕ} (hq : 1 ≤ q) {a b : ℝ} (ha : 0 < a) (hab : a < b) {C : ℝ}
  (hC : 0 < C) {lam ℓ N μ : ℝ}

theorem sourceRowMass_nonneg
    (i : SourceRowIndex d D M q a b C lam ℓ N μ) :
    0 ≤ (sourceRowData d k D M q a b C lam ℓ N μ).rowMass i := by
  cases i with
  | inl p => exact finePairRowMass_nonneg p
  | inr i =>
    cases i with
    | inl _ => exact signedMarkMass_nonneg
    | inr i => exact (higherBandFamily_mass_positive d k D M q a b C lam ℓ N μ i).le

include hq ha hab hC

end

section
/-! All primitive source guards for the complete singleton, pair, and
higher coarse/fine row family. Numerical guards are the only inputs. -/

attribute [local instance] Classical.propDecidable

section
variable {d : ℕ} (C : ModelConstants d) (k D : ℕ)

theorem high_source_interval_numeric {M : ℝ}
    (hM : highCenterResolutionThreshold C ≤ M) :
    0 < C.densityLower+1/M ∧ C.densityLower+1/M < C.densityUpper-1/M := by
  have hg := highCenterResolution_guards C hM
  have hM0 : 0 < M := by bound
  constructor
  · linarith [C.densityLower_pos,one_div_pos.mpr hM0]
  · linarith [hg.2,highCenterRadius_pos C,(highCenterRadius_le_margins C).1,
      (highCenterRadius_le_margins C).2]

def completeSourceRows (M q : ℕ)
    (Cfr lam ℓ N μ : ℝ) :=
  sourceRowData d k D M q (C.densityLower+1/(M : ℝ))
    (C.densityUpper-1/(M : ℝ)) Cfr lam ℓ N μ

end

/-- Restricting primitive guards to one genuine positive row preserves
all of them. The one-row total is its actual variation mass. -/
theorem HighUnionSourceGuards.restrict {d k F : ℕ} {I : Type*} [Fintype I] {E : I → Type*}
    [∀ i, MeasurableSpace (E i)] {C : ModelConstants d} {M Cfr : ℝ}
    {R : HighUnionRowData d k F I E} (G : HighUnionSourceGuards C M Cfr R)
    (i : I) (hpos : 0 < R.rowMass i) :
    HighUnionSourceGuards C M Cfr (highUnionRowRestrict R i) where
  resolution := G.resolution
  frame := G.frame
  row_probability := fun _ => G.row_probability i
  mass_nonneg := fun _ => G.mass_nonneg i
  total_positive := by simpa [highRowTotalMass,highUnionRowRestrict] using hpos
  activation_measurable := fun _ => G.activation_measurable i
  activation_bound := fun _ => G.activation_bound i
  activation_centered := fun _ => G.activation_centered i
  slope_measurable := fun j _ => G.slope_measurable j i
  slope_integrable := fun j x _ => G.slope_integrable j x i
  slope_centered := fun j x _ => G.slope_centered j x i
  intercept_measurable := fun _ => G.intercept_measurable i
  intercept_interval := fun _ => G.intercept_interval i
  row_reset_interval := fun j _ => G.row_reset_interval j i
  vector_measurable := fun _ => G.vector_measurable i
  time_measurable := fun _ => G.time_measurable i
  vector_ball := fun _ => G.vector_ball i
  time_interval := fun _ => G.time_interval i

/-- The complete actual source family satisfies every primitive source
condition from numerical guards alone. In particular the final prior is
not restricted to the pair rows or a single higher-target packet. -/
theorem completeSourceRows_guards {d : ℕ} (C : ModelConstants d) [NeZero d]
    (k D M q : ℕ) (hD : 3 ≤ D) (hq : 1 ≤ q)
    (hM : highCenterResolutionThreshold C ≤ (M : ℝ))
    (Cfr lam ℓ N μ : ℝ) (hCfr : 1 ≤ Cfr) (hℓ : 0 < ℓ) (hℓN : ℓ < N) :
    HighUnionSourceGuards C (M : ℝ) Cfr (completeSourceRows C k D M q Cfr lam ℓ N μ) := by
  let a := C.densityLower+1/(M : ℝ)
  let b := C.densityUpper-1/(M : ℝ)
  obtain ⟨ha,hab⟩ := @high_source_interval_numeric _ C (M : ℝ) hM
  have hCf : 0 < Cfr := by linarith
  have hcomp (i : SourceRowIndex d D M q a b Cfr lam ℓ N μ) :
      HighUnionSourceGuards C (M : ℝ) Cfr (sourceRowComponent d k D M q a b Cfr lam ℓ N μ i) := by
    cases i with
    | inl p =>
      have finePairSourceRows_guards :
          HighUnionSourceGuards C (M : ℝ) Cfr (finePairSourceRows C k D M q Cfr ℓ N) := by
        let a := C.densityLower+1/(M : ℝ)
        let b := C.densityUpper-1/(M : ℝ)
        have hg := @highCenterResolution_guards _ C (M : ℝ) hM
        have hM0 : (0 : ℝ) < M := by grind
        have hr := highCenterRadius_pos C
        have hmargin := highCenterRadius_le_margins C
        have ha : 0 < a := by dsimp [a]; linarith [C.densityLower_pos, one_div_pos.mpr hM0]
        have hab : a < b := by bound
        have hCf : 0 < Cfr := by linarith
        have hpos := @finePairRowMass_positive d _ D hD M q hq a b ha hab Cfr hCf ℓ N hℓ hℓN
        refine {
          resolution := hM
          frame := hCfr
          row_probability := ?_
          mass_nonneg := ?_
          total_positive := ?_
          activation_measurable := ?_
          activation_bound := ?_
          activation_centered := ?_
          slope_measurable := ?_
          slope_integrable := ?_
          slope_centered := ?_
          intercept_measurable := ?_
          intercept_interval := ?_
          row_reset_interval := ?_
          vector_measurable := ?_
          time_measurable := ?_
          vector_ball := ?_
          time_interval := ?_ }
        · exact finePairRowLaw_probability hpos
        · exact finePairRowMass_nonneg
        · exact Finset.sum_pos' (fun i _ => (hpos i).le) ⟨.unit, Finset.mem_univ _, hpos .unit⟩
        · exact finePairRowActivation_measurable hpos
        · exact finePairRowActivation_bound
        · exact finePairRowActivation_centered hpos
        · exact finePairRowSlope_joint_measurable a b
        · exact finePairRowSlope_integrable hpos ha hab
        · exact finePairRowSlope_centered hpos ha hab
        · exact finePairRowIntercept_measurable a b
        · exact finePairRowIntercept_mem hab.le
        · exact finePairRow_reset_interval a b ha hab
        · exact finePairRowVector_measurable Cfr
        · exact finePairRowTime_measurable
        · exact finePairRowVector_ball hCf
        · exact finePairRowTime_unit
      exact finePairSourceRows_guards.restrict p
        (finePairRowMass_positive d hD hq ha hab hCf hℓ hℓN p)
    | inr i =>
      cases i with
      | inl _ =>
        change
          HighUnionSourceGuards C (M : ℝ) Cfr
            (singletonRowData d k D q (C.densityLower+1/(M : ℝ)) (C.densityUpper-1/(M : ℝ)) Cfr)
        let a := C.densityLower+1/(M : ℝ)
        let b := C.densityUpper-1/(M : ℝ)
        obtain ⟨ha,hab⟩ := high_source_interval_numeric C hM
        have hCf : 0 < Cfr := by linarith
        have hpos := singletonRowMass_positive d D q hq ha hab hCf
        let A := fun _ : Unit => finePairUnitMatrix d D
        have hA : ∀ i j, Measurable (fun ζ : Unit => A ζ i j) := fun _ _ => measurable_const
        have hc : Integrable (separatedMatrixCost A) (Measure.dirac ()) := by
          simp [A,separatedMatrixCost]
        refine {
          resolution := hM
          frame := hCfr
          row_probability := fun _ => singletonRow_probability d k D q hq ha hab hCf
          mass_nonneg := fun _ => hpos.le
          total_positive := ?_
          activation_measurable := fun _ => absoluteActivation_measurable
            (highPacketMarkWeight_measurable D q Cfr hA)
          activation_bound := fun _ => highPacketActivation_bound
          activation_centered := fun _ => highPacketActivation_centered hA hc
            hpos
          slope_measurable := ?_
          slope_integrable := ?_
          slope_centered := ?_
          intercept_measurable := fun _ => highPacketIntercept_measurable a b D (r := 1) D q
          intercept_interval := fun _ e => (densityPacketAtom_mem a b hab.le D 1 D e.2.1).1
          row_reset_interval := ?_
          vector_measurable := ?_
          time_measurable := ?_
          vector_ball := fun _ _ => covarianceAtom_mem_ball Cfr hCf _ _ _ _
          time_interval := fun _ _ => responseNode_mem_unit q _ }
        · simpa [highRowTotalMass,singletonRowData,a,b] using hpos
        · intro j i
          exact (highPacketSlope_measurable a b D (r := 1) D q (B := fun _ : Unit => fun _ => (1 : ℝ))
            (fun _ => measurable_const)).comp measurable_fst
        · intro j x i
          exact highPacketSlope_integrable (σ := Measure.dirac ()) a b ha hab D 1 D q (by norm_num) Cfr A hA hc hpos
            (B := fun _ : Unit => fun _ => (1 : ℝ)) (fun _ => measurable_const) (by intro _ _; norm_num)
        · intro j x i
          exact highPacketAbsoluteLaw_slope_integral_zero (σ := Measure.dirac ()) a b ha hab D 1 D q (by norm_num)
            Cfr A hA hc hpos (B := fun _ : Unit => fun _ => (1 : ℝ)) (fun _ => measurable_const) (by intro _ _; norm_num)
        · intro j i e x v hv
          have hh := @localDensityReset_mem_interval _ a b ha hab 1 (by norm_num)
            (densityPacketAtom a b D 1 D e.2.1).1 (densityPacketAtom_mem a b hab.le D 1 D e.2.1).1
            (densityPacketAtom a b D 1 D e.2.1).2 (densityPacketAtom_mem a b hab.le D 1 D e.2.1).2
            (fun _ : Unit => v) (fun _ _ => (1 : ℝ)) () hv (by intro _; norm_num)
          convert hh using 1 <;> dsimp [singletonRowData,highPacketSlope,highPacketIntercept,localDensityReset] <;>
            ring
        · intro i γ
          exact (measurable_of_countable (fun h : HighPacketMarkIndex (HighFrameIndex d D) D 1 D q =>
            (@highResponseMarkAtom _ _ Cfr q h.2).2 γ)).comp measurable_snd
        fun_prop
      | inr i =>
        exact higherBandSourceRow_guards C k (higherBandFamilyTarget i.val)
          (higherBandFamilyGuardDegree M i.val) D q
          (by have hh := (higherBandFamily_target_bounds d D M q a b Cfr lam ℓ N μ i).1; omega)
          (M : ℝ) Cfr lam ℓ (higherBandFamilyUpper d ℓ N μ i.val) i.val.2 hM hCfr
          i.property.1 i.property.2.2.2
  exact {
    resolution := hM
    frame := hCfr
    row_probability := fun i => (hcomp i).row_probability ()
    mass_nonneg := fun i => (hcomp i).mass_nonneg ()
    total_positive := by
      apply (@singletonRowMass_positive d D q hq a b ha hab Cfr hCf).trans_le
      exact Finset.single_le_sum (fun i _ => sourceRowMass_nonneg i)
        (Finset.mem_univ (Sum.inr (Sum.inl ())))
    activation_measurable := fun i => (hcomp i).activation_measurable ()
    activation_bound := fun i => (hcomp i).activation_bound ()
    activation_centered := fun i => (hcomp i).activation_centered ()
    slope_measurable := fun j i => (hcomp i).slope_measurable j ()
    slope_integrable := fun j x i => (hcomp i).slope_integrable j x ()
    slope_centered := fun j x i => (hcomp i).slope_centered j x ()
    intercept_measurable := fun i => (hcomp i).intercept_measurable ()
    intercept_interval := fun i => (hcomp i).intercept_interval ()
    row_reset_interval := fun j i => (hcomp i).row_reset_interval j ()
    vector_measurable := fun i => (hcomp i).vector_measurable ()
    time_measurable := fun i => (hcomp i).time_measurable ()
    vector_ball := fun i => (hcomp i).vector_ball ()
    time_interval := fun i => (hcomp i).time_interval () }
end

section
/-! Response-coordinate elimination for arbitrary finite complete-row
unions. The structural assumptions concern the uncentered primitive row
packet and its density-mark projection, and are discharged by actual
finite response rules in the concrete source family. -/

attribute [local instance] Classical.propDecidable

/-- Response-independent raw densities and actual uncentered response
cancellation imply canonical-history mass indicator cancellation for any
finite tagged row union. -/
theorem highUnionSourceMass_append_indicator_zero_of_density_projection
    {d k F : ℕ} [NeZero k] [LinearOrder (HighWindowLabels d k)]
    {I : Type*} [Fintype I] {E : I → Type*} [∀ i, MeasurableSpace (E i)]
    [∀ i, StandardBorelSpace (E i)] {C : ModelConstants d}
    {R : HighUnionRowData d k F I E} {M Cfr : ℝ} (G : HighUnionSourceGuards C M Cfr R)
    (hpos : ∀ i, 0 < R.rowMass i)
    {D : I → Type*} [∀ i, MeasurableSpace (D i)]
    {project : (i : I) → E i → D i} {lift : (i : I) → D i → E i}
    (hlift : ∀ i, Measurable (lift i))
    (hSlope : ∀ j i e x, R.rowSlope j i e x = R.rowSlope j i (lift i (project i e)) x)
    (hIntercept : ∀ i e, R.rowIntercept i e = R.rowIntercept i (lift i (project i e)))
    (hRowZero : ∀ i, ∀ H : D i → ℝ, Measurable H → ∀ L : ℝ,
      (∀ z, ‖H z‖ ≤ L) → (∫ e, R.rowActivation i e * H (project i e) ∂(R.rowLaw i)) = 0)
    {j : HighWindowLabels d k}
    {h : HistoryMarked (fun i j => j ∈ highNeighborLabels i) (HighUnionMark E)}
    {S : Set ℝ} (hS : MeasurableSet S) :
    (∫ e, S.indicator (fun _ : ℝ => (1 : ℝ))
      (highUnionSourceMass C R (historyMarkedAppend
        (fun {_ _} h => highNeighborLabels_symmetric h) j (h,e))) *
      highUnionActivation R (highCenterMix C) e ∂highUnionLaw R (highCenterMix C)) = 0 := by
  letI : StandardBorelSpace (HighUnionMark E) := highUnionMark_standardBorel
  let Fobs := fun e => S.indicator (fun _ : ℝ => (1 : ℝ))
    (highUnionSourceMass C R (historyMarkedAppend
      (fun {_ _} h => highNeighborLabels_symmetric h) j (h,e)))
  have hF : Measurable Fobs := (measurable_const.indicator hS).comp
    ((highUnionSourceMass_measurable C R G).comp
      ((historyMarkedAppend_measurable _ j).comp (measurable_const.prodMk measurable_id)))
  have hFbound (e) : ‖Fobs e‖ ≤ 1 :=
    (norm_indicator_le_norm_self (s := S) (fun _ : ℝ => (1 : ℝ)) _).trans_eq (by simp)
  have hmass (i : I) (e : E i) :
      highUnionSourceMass C R (historyMarkedAppend
        (fun {_ _} h => highNeighborLabels_symmetric h) j (h,Sum.inl ⟨i,e⟩)) =
      highUnionSourceMass C R (historyMarkedAppend
        (fun {_ _} h => highNeighborLabels_symmetric h) j
          (h,Sum.inl ⟨i,lift i (project i e)⟩)) := by
    unfold highUnionSourceMass
    apply integral_congr_ae
    filter_upwards [] with x
    change (highUnionSourceState C R _).1 x = (highUnionSourceState C R _).1 x
    rw [highUnionSourceState_append,highUnionSourceState_append]
    change (if x ∈ highTorusPatch d k j then R.rowSlope j i e x * _ + R.rowIntercept i e else _) =
      (if x ∈ highTorusPatch d k j then R.rowSlope j i (lift i (project i e)) x * _ +
        R.rowIntercept i (lift i (project i e)) else _)
    grind
  have hrow (i : I) : (∫ e, R.rowActivation i e * Fobs (Sum.inl ⟨i,e⟩) ∂(R.rowLaw i)) = 0 := by
    let Hi := fun z => Fobs (Sum.inl ⟨i,lift i z⟩)
    have hHi := hF.comp
      (measurable_inl.comp ((rowSigmaMk_measurable i).comp (hlift i)))
    have hf (e : E i) :=
      congrArg (S.indicator (fun _ : ℝ => (1 : ℝ))) (hmass i e)
    apply Eq.trans (integral_congr_ae (Filter.Eventually.of_forall (fun e => congrArg _ (hf e))))
    exact hRowZero i Hi hHi 1 (fun z => hFbound _)
  change (∫ e, Fobs e * highUnionActivation R (highCenterMix C) e ∂highUnionLaw R (highCenterMix C)) = 0
  apply Eq.trans (integral_congr_ae (Filter.Eventually.of_forall (fun e => mul_comm _ _)))
  apply Eq.trans (highUnionSource_bounded_action C G hpos Fobs hF hFbound)
  simp [*]
end

section
/-! Actual canonical mass cancellation for the entire source packet,
including the singleton, all three pair rows, and every selected higher
coarse/fine row. Primitive cancellation is proved from finite response
atoms on the true carrier spaces. -/

attribute [local instance] Classical.propDecidable

abbrev SourceRowDensityMark (d D M q : ℕ) (a b C lam ℓ N μ : ℝ) :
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
  | inr i => cases i <;> dsimp [SourceRowDensityMark] <;> infer_instance

def sourceRowDensityProj (d D M q : ℕ) (a b C lam ℓ N μ : ℝ) :
    (i : SourceRowIndex d D M q a b C lam ℓ N μ) →
      SourceRowMark d D M q a b C lam ℓ N μ i → SourceRowDensityMark d D M q a b C lam ℓ N μ i
  | .inl p => finePairRowDensityProj d D M q p
  | .inr (.inl _) => fun e => (e.1,e.2.1)
  | .inr (.inr _) => fun e => (e.1,e.2.1)

def sourceRowDensityLift {d D : ℕ} (M q : ℕ) (a b C lam ℓ N μ : ℝ)
    (r : HighResponseMarkIndex (HighFrameIndex d D) q) :
    (i : SourceRowIndex d D M q a b C lam ℓ N μ) →
      SourceRowDensityMark d D M q a b C lam ℓ N μ i → SourceRowMark d D M q a b C lam ℓ N μ i
  | .inl p => finePairRowWithResponse d D M q p r
  | .inr (.inl _) => fun e => (e.1,(e.2,r))
  | .inr (.inr _) => fun e => (e.1,(e.2,r))

section
variable (d k D M q : ℕ) (a b C lam ℓ N μ : ℝ)
  (r : HighResponseMarkIndex (HighFrameIndex d D) q) (j : HighWindowLabels d k)
  (i : SourceRowIndex d D M q a b C lam ℓ N μ)
  (e : SourceRowMark d D M q a b C lam ℓ N μ i)

theorem sourceRowDensityLift_measurable :
    Measurable (sourceRowDensityLift M q a b C lam ℓ N μ r i) := by
  cases i with
  | inl p => cases p <;> exact measurable_fst.prodMk (measurable_snd.prodMk measurable_const)
  | inr i => cases i <;> exact measurable_fst.prodMk (measurable_snd.prodMk measurable_const)

theorem sourceRow_density_projection_slope
    (x : Covariate d) :
    (sourceRowData d k D M q a b C lam ℓ N μ).rowSlope j i e x =
    (sourceRowData d k D M q a b C lam ℓ N μ).rowSlope j i
      (sourceRowDensityLift M q a b C lam ℓ N μ r i
        (sourceRowDensityProj d D M q a b C lam ℓ N μ i e)) x := by
  cases i with
  | inl p => cases p <;> rfl
  | inr i => cases i <;> rfl

theorem sourceRow_density_projection_intercept :
    (sourceRowData d k D M q a b C lam ℓ N μ).rowIntercept i e =
    (sourceRowData d k D M q a b C lam ℓ N μ).rowIntercept i
      (sourceRowDensityLift M q a b C lam ℓ N μ r i
        (sourceRowDensityProj d D M q a b C lam ℓ N μ i e)) := by
  cases i with
  | inl p => cases p <;> rfl
  | inr i => cases i <;> rfl

end

section
variable (d : ℕ) [NeZero d] (k D M q : ℕ) (hD : 3 ≤ D) (hq : 1 ≤ q) (a b : ℝ) (ha : 0 < a)
  (hab : a < b) (C : ℝ) (hC : 0 < C) (lam ℓ N μ : ℝ) (hℓ : 0 < ℓ) (hℓN : ℓ < N)
  (hpos : ∀ i, 0 < (sourceRowData d k D M q a b C lam ℓ N μ).rowMass i)
  (i : SourceRowIndex d D M q a b C lam ℓ N μ)
include hpos

theorem sourceRow_density_observable_zero
    (H : SourceRowDensityMark d D M q a b C lam ℓ N μ i → ℝ) (hH : Measurable H)
    (B : ℝ) (hB : ∀ z, ‖H z‖ ≤ B) :
    (∫ e, (sourceRowData d k D M q a b C lam ℓ N μ).rowActivation i e *
      H (sourceRowDensityProj d D M q a b C lam ℓ N μ i e)
      ∂(sourceRowData d k D M q a b C lam ℓ N μ).rowLaw i) = 0 := by
  cases i with
  | inl p =>
    have hpos := fun p => hpos (Sum.inl p)
    cases p
    · exact highPacketAbsoluteLaw_density_observable_zero (Measure.dirac ()) a b D 2 D q C
        (fun _ => finePairUnitMatrix d D) (fun _ _ => measurable_const) (integrable_const _)
        (hpos .unit) H hH B hB
    · exact highPacketAbsoluteLaw_density_observable_zero (finePairTimeFieldMeasure d 0 ℓ)
        a b D 2 D q C _ (finePairTimeMatrix_measurable d _)
        (finePairTimeMatrix_cost_integrable d 0 ℓ _) (hpos .coarse) H hH B hB
    · exact finePairPacketAbsoluteLaw_density_observable_zero (finePairTimeFieldMeasure d ℓ N)
        a b M q C _ (finePairTimeMatrix_measurable d _)
        (finePairTimeMatrix_cost_integrable d ℓ N _) (hpos .fine) H hH B hB
  | inr i =>
    cases i with
    | inl _ =>
      exact highPacketAbsoluteLaw_density_observable_zero (Measure.dirac ()) a b D 1 D q C
        (fun _ => finePairUnitMatrix d D) (fun _ _ => measurable_const) (integrable_const _)
        (hpos (.inr (.inl ()))) H hH B hB
    | inr i =>
      let r := higherBandFamilyTarget i.val
      let T := higherBandFamilyUpper d ℓ N μ i.val
      let fine := i.val.2
      letI := higherBandCarrierMeasure_finite d r ℓ T i.property.1 fine
      exact highPacketAbsoluteLaw_density_observable_zero _ a b (higherBandFamilyGuardDegree M i.val) r D q C _
        (higherBandCarrierAmplitude_measurable d r D lam fine)
        (higherBandCarrierAmplitude_cost_integrable d r D lam ℓ T i.property.1 fine)
        (hpos (.inr (.inr i))) H hH B hB

omit hpos
include hD hq ha hab hC hℓ hℓN

theorem sourceRowMass_positive_actual :
    0 < (sourceRowData d k D M q a b C lam ℓ N μ).rowMass i := by
  cases i with
  | inl p => exact finePairRowMass_positive d hD hq ha hab hC hℓ hℓN p
  | inr i =>
    cases i with
    | inl _ => exact singletonRowMass_positive d D q hq ha hab hC
    | inr i => exact higherBandFamily_mass_positive d k D M q a b C lam ℓ N μ i

end

/-- Genuine canonical append annihilation for the complete actual source
family, with only the original construction's numerical guards. -/
theorem completeSourceMass_append_indicator_zero {d k D M q : ℕ}
    [NeZero d] [NeZero k] [LinearOrder (HighWindowLabels d k)]
    {C : ModelConstants d} (hD : 3 ≤ D) (hq : 1 ≤ q)
    (hM : highCenterResolutionThreshold C ≤ (M : ℝ))
    {Cfr lam ℓ N μ : ℝ} (hCfr : 1 ≤ Cfr) (hℓ : 0 < ℓ) (hℓN : ℓ < N)
    (j : HighWindowLabels d k)
    (h : HistoryMarked (fun i j => j ∈ highNeighborLabels i)
      (HighUnionMark (SourceRowMark d D M q (C.densityLower+1/(M : ℝ))
        (C.densityUpper-1/(M : ℝ)) Cfr lam ℓ N μ))) (S : Set ℝ) (hS : MeasurableSet S) :
    (∫ e, S.indicator (fun _ : ℝ => (1 : ℝ))
      (highUnionSourceMass C (completeSourceRows C k D M q Cfr lam ℓ N μ)
        (historyMarkedAppend
          (fun {_ _} h => highNeighborLabels_symmetric h) j (h,e))) *
      highUnionActivation (completeSourceRows C k D M q Cfr lam ℓ N μ) (highCenterMix C) e
      ∂highUnionLaw (completeSourceRows C k D M q Cfr lam ℓ N μ) (highCenterMix C)) = 0 := by
  let a := C.densityLower+1/(M : ℝ)
  let b := C.densityUpper-1/(M : ℝ)
  obtain ⟨ha,hab⟩ := high_source_interval_numeric C hM
  have hpos := sourceRowMass_positive_actual d k D M q hD hq a b ha hab Cfr (by linarith) lam ℓ N μ hℓ hℓN
  let β₀ : HighFrameIndex d D := ⟨fun _ => 0,by simp⟩
  let r₀ : HighResponseMarkIndex (HighFrameIndex d D) q := ((β₀,β₀),(false,false),0)
  exact highUnionSourceMass_append_indicator_zero_of_density_projection
    (completeSourceRows_guards C k D M q hD hq hM Cfr lam ℓ N μ hCfr hℓ hℓN) hpos
    (sourceRowDensityLift_measurable d D M q a b Cfr lam ℓ N μ r₀)
    (sourceRow_density_projection_slope d k D M q a b Cfr lam ℓ N μ r₀)
    (sourceRow_density_projection_intercept d k D M q a b Cfr lam ℓ N μ r₀)
    (sourceRow_density_observable_zero d k D M q a b Cfr lam ℓ N μ hpos) hS
end

section
/-! The complete singleton, pair, and higher coarse/fine packet source
has a genuine time-independent raw mass law. -/

attribute [local instance] Classical.propDecidable

variable {d k D M q : ℕ} [NeZero d] [NeZero k] [LinearOrder (HighWindowLabels d k)]
    (C : ModelConstants d) (hD : 3 ≤ D) (hq : 1 ≤ q)
    (hM : highCenterResolutionThreshold C ≤ (M : ℝ))
    (Cfr lam ℓ N μ : ℝ) (hCfr : 1 ≤ Cfr) (hℓ : 0 < ℓ) (hℓN : ℓ < N)
include hD hq hM hCfr hℓ hℓN

theorem completeSourceRows_mass_positive (i : SourceRowIndex d D M q
    (C.densityLower+1/(M : ℝ)) (C.densityUpper-1/(M : ℝ)) Cfr lam ℓ N μ) :
    0 < (completeSourceRows C k D M q Cfr lam ℓ N μ).rowMass i := by
  obtain ⟨ha,hab⟩ := high_source_interval_numeric C hM
  exact sourceRowMass_positive_actual d k D M q hD hq _ _ ha hab Cfr
    (by linarith) lam ℓ N μ hℓ hℓN i

variable (T : ℝ) (hT : 0 ≤ T)
  (hsmall : T * (highRowTotalMass (completeSourceRows C k D M q Cfr lam ℓ N μ).rowMass /
      highCenterMix C) / historyReferenceRho (3^d) ≤ 1 / (2+8*((3^d : ℕ):ℝ)^2)) (t : ℝ)
  (ht : t ∈ Icc 0 T)
include hT hsmall ht

/-- Actual canonical append cancellation closes mass-law invariance for
all retained rows, including every higher coarse/fine target. -/
theorem completeSourceMass_prior_law :
    Measure.map (highUnionSourceMass C (completeSourceRows C k D M q Cfr lam ℓ N μ))
      (historyMarkedPrior (fun i j => j ∈ highNeighborLabels i) (3^d) t
        (highUnionLaw (completeSourceRows C k D M q Cfr lam ℓ N μ) (highCenterMix C))
        (highUnionActivation (completeSourceRows C k D M q Cfr lam ℓ N μ) (highCenterMix C))) =
    Measure.map (highUnionSourceMass C (completeSourceRows C k D M q Cfr lam ℓ N μ))
      (historyMarkedReference (fun i j => j ∈ highNeighborLabels i) (3^d)
        (highUnionLaw (completeSourceRows C k D M q Cfr lam ℓ N μ) (highCenterMix C))) :=
  highUnionSourceMass_prior_law_of_append_annihilation C _
    (completeSourceRows_guards C k D M q hD hq hM Cfr lam ℓ N μ hCfr hℓ hℓN)
    (completeSourceRows_mass_positive C hD hq hM Cfr lam ℓ N μ hCfr hℓ hℓN)
    T hT hsmall
    (completeSourceMass_append_indicator_zero hD hq hM hCfr hℓ hℓN) t ht
end

end NearlyMinimax
