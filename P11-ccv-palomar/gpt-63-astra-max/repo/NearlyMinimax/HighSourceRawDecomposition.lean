module

public import NearlyMinimax.OrdinaryFineAliasSpatialEnergy

@[expose] public section

noncomputable section
set_option maxHeartbeats 1400000
open MeasureTheory Set
set_option backward.isDefEq.respectTransparency false

namespace NearlyMinimax

section
/-! Exact count decomposition of the actual complete source packets.
The statements below evaluate genuine signed integrals; no local action
identity or count cancellation is supplied as a hypothesis. -/

attribute [local instance] Classical.propDecidable

section
variable {d n : ℕ} (ad bd lam L T : ℝ) (ha : 0 < ad) (hab : ad < bd) (hT : 1 ≤ T)
  (r m D q : ℕ) (hr : 1 ≤ r) (hD : 1 ≤ D) (hnD : n ≤ D) (hnm : n ≤ m) (hne : n ≠ r)
  (hnr : n < r) (C : ℝ) (fine : Bool) (U : Fin n → Covariate d) (hU : ∀ i j, |U i j| ≤ 2)
  (p : Fin n → ℝ) (hp : ∀ i, p i ∈ Icc ad bd) (c : HighFrameIndex d D → ℝ)
  (Φ : (HighFrameIndex d D → ℝ) → ℝ)

variable {D}

def higherBandFirstAction : ℝ :=
  ∫ᵛ e, highPacketObservable ad bd C c
    (fun ζ z eps => ∏ i, localDensityReset ad bd z eps p
      (fun i l => higherBandCarrierFactor d r lam fine ζ l (U i)) i) Φ e
    ∂<•higherBandSignedRow d r m D q ad bd C lam L T fine

include ha hab hT hr hU hp

include hD hnD

variable {ad bd T r fine U p}

theorem higherBandFirstAction_count_expansion :
    higherBandFirstAction ad bd lam L T r m q C fine U p c Φ =
      densityCountCoefficient ad bd m r n *
        ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard r, (∏ i ∈ S, p i) *
          responseMatrixAction q C
            (separatedSubsetMatrix (higherBandCarrierMeasure d r L T fine)
              (fun ζ i l => higherBandCarrierFactor d r lam fine ζ l (U i))
              (higherBandCarrierAmplitude d r D lam fine) S) c Φ := by
  have higherBandFirstAction_eq_packet :
      higherBandFirstAction ad bd lam L T r m q C fine U p c Φ =
        highSeparatedPacketAction (higherBandCarrierMeasure d r L T fine)
          ad bd m r D q C (higherBandCarrierAmplitude d r D lam fine) c
          (fun ζ z eps => ∏ i, localDensityReset ad bd z eps p
            (fun i l => higherBandCarrierFactor d r lam fine ζ l (U i)) i) Φ := by
    letI := higherBandCarrierMeasure_finite d r L T hT fine
    have hm (i : Fin n) (l : Fin r) :
        Measurable (fun ζ => higherBandCarrierFactor d r lam fine ζ l (U i)) :=
      (higherBandCarrierFactor_joint_measurable d r lam fine l).comp
        (measurable_id.prodMk measurable_const)
    have hG (z : ℝ) (eps : Fin r → ℝ) : Measurable
        (fun ζ => ∏ i, localDensityReset ad bd z eps p
          (fun i l => higherBandCarrierFactor d r lam fine ζ l (U i)) i) := by
      apply Finset.measurable_fun_prod
      intro i _
      unfold localDensityReset
      fun_prop
    have hb (ζ : HigherBandCarrier d r fine) (e : HighDensityMarkIndex m r D)
        (i : Fin n) : |localDensityReset ad bd
          (densityPacketAtom ad bd m r D e).1 (densityPacketAtom ad bd m r D e).2 p
          (fun i l => higherBandCarrierFactor d r lam fine ζ l (U i)) i| ≤ bd := by
      have he := densityPacketAtom_mem ad bd hab.le m r D e
      have hh := localDensityReset_mem_interval ad bd ha hab r hr he.1 he.2 p
        (fun i l => higherBandCarrierFactor d r lam fine ζ l (U i)) i (hp i)
        (fun l => higherBandCarrierFactor_bound d r lam fine ζ l (hU i))
      grind
    exact highPacketSignedMeasure_factor_integral ad bd C
      (higherBandCarrierAmplitude_measurable d r D lam fine)
      (higherBandCarrierAmplitude_cost_integrable d r D lam L T hT fine) hG (pow_nonneg (ha.trans hab).le n)
      (fun ζ e => finite_density_product_abs_bound (ha.trans hab).le (hb ζ e)) (finePairResponseAtomBound_le q C c Φ)
  rw [higherBandFirstAction_eq_packet]
  have hm (i : Fin n) (l : Fin r) :
      Measurable (fun ζ => higherBandCarrierFactor d r lam fine ζ l (U i)) :=
    (higherBandCarrierFactor_joint_measurable d r lam fine l).comp
      (measurable_id.prodMk measurable_const)
  simpa only [Finset.card_univ, Fintype.card_fin] using
    highSeparatedPacketAction_row ha hab
      m r D q hr hD Finset.univ (by simpa using hnD) p hm
      (fun ζ i l => higherBandCarrierFactor_bound d r lam fine ζ l (hU i)) C
      (higherBandCarrierAmplitude_measurable d r D lam fine)
      (higherBandCarrierAmplitude_cost_integrable d r D lam L T hT fine) c Φ

include hnr

theorem higherBandFirstAction_zero_small_count :
    higherBandFirstAction ad bd lam L T r m q C fine U p c Φ = 0 := by
  rw [higherBandFirstAction_count_expansion lam L ha hab hT m q hr hD hnD
    C hU hp c Φ]
  have he : (Finset.univ : Finset (Fin n)).powersetCard r = ∅ :=
    Finset.powersetCard_eq_empty.mpr (by simpa using hnr)
  simp [*]

omit hnr
include hnm hne

theorem higherBandFirstAction_zero_other_count :
    higherBandFirstAction ad bd lam L T r m q C fine U p c Φ = 0 := by
  by_cases hnr : n < r
  · exact higherBandFirstAction_zero_small_count lam L ha hab hT m q hr hD hnD
      hnr C hU hp c Φ
  rw [higherBandFirstAction_count_expansion lam L ha hab hT m q hr hD hnD
    C hU hp c Φ,
    densityCountCoefficient_exact ad bd ha hab m hr (by omega) hnm, if_neg hne, zero_mul]

end

section
variable {d n : ℕ} (ad bd : ℝ) {D : ℕ} (lam : ℝ) (hlam : 0 ≤ lam) (L T : ℝ) (hL : 0 < L)
  (hT : 1 ≤ T) (fine : Bool) (S : Finset (Fin n)) (hS : 2 ≤ S.card)
  (z : CardinalSeparatedMark d S.card) (U : Fin n → Covariate d)

theorem cardinal_density_subset_sym_eq :
    densitySeparatedSym (fun i l => cardinalSeparatedFactor lam z l (U i)) S =
      cardinalSeparatedSymmetricFactor lam z (spatialSubsetConfiguration S U) := by
  let e :=
    ((Fintype.equivFin S).trans (finCongr (Fintype.card_coe S))).symm
  rw [densitySeparatedSym_eq_permutation_average e]
  unfold cardinalSeparatedSymmetricFactor
  congr 1
  apply Fintype.sum_equiv (Equiv.inv (Equiv.Perm (Fin S.card)))
  intro τ
  have h := Equiv.prod_comp τ
    (fun l => cardinalSeparatedFactor lam z l (U (e (τ.symm l)).val))
  simp only [Equiv.symm_apply_apply] at h
  convert h using 1
  rfl

def higherBandActualMatrix : HighFrameIndex d D → HighFrameIndex d D → ℝ :=
  if fine then globalCardinalBandMatrix lam L T U else integratedCardinalMatrix lam T U

include hlam hL hT hS in
theorem higherBand_subset_matrix_actual
    (hU : ∀ i j, |U i j| ≤ 2) :
    separatedSubsetMatrix (higherBandCarrierMeasure d S.card L T fine)
      (fun ζ i l => higherBandCarrierFactor d S.card lam fine ζ l (U i))
      (higherBandCarrierAmplitude d S.card D lam fine) S =
      higherBandActualMatrix lam L T fine (spatialSubsetConfiguration S U) := by
  have hb : ∀ l j, |spatialSubsetConfiguration S U l j| ≤ 2 := fun l => hU _
  funext β β'
  cases fine
  · change (∫ z, densitySeparatedSym
        (fun i l => cardinalSeparatedFactor lam z l (U i)) S *
        cardinalSeparatedAmplitude lam z β β' ∂cardinalSeparatedMeasure d S.card T) = _
    simp_rw [cardinal_density_subset_sym_eq]
    exact (integrated_cardinal_symmetric_separated_exact lam hlam hT hb β β').symm
  · change (∫ z, densitySeparatedSym
        (fun i l => cardinalSeparatedFactor lam z.2 l (U i)) S *
        cardinalBandAmplitude lam z β β' ∂cardinalBandMeasure d S.card L T) = _
    simp_rw [cardinal_density_subset_sym_eq]
    exact (integrated_cardinal_actual_band_separated_exact hS hlam hL hT hb β β').symm

theorem higherBandFirstAction_actual_count_expansion
    (ha : 0 < ad) (hab : ad < bd) (hlam : 0 ≤ lam)
    (hL : 0 < L) (hT : 1 ≤ T) {r m D q : ℕ} (hr : 2 ≤ r) (hD : 1 ≤ D) (hnD : n ≤ D)
    {C : ℝ} {fine : Bool} {U : Fin n → Covariate d} (hU : ∀ i j, |U i j| ≤ 2)
    {p : Fin n → ℝ} (hp : ∀ i, p i ∈ Icc ad bd)
    {c : HighFrameIndex d D → ℝ} {Φ : (HighFrameIndex d D → ℝ) → ℝ} :
    higherBandFirstAction ad bd lam L T r m q C fine U p c Φ =
      densityCountCoefficient ad bd m r n *
        ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard r, (∏ i ∈ S, p i) *
          responseMatrixAction q C
            (higherBandActualMatrix lam L T fine (spatialSubsetConfiguration S U)) c Φ := by
  rw [higherBandFirstAction_count_expansion lam L ha hab hT m q (by omega)
    hD hnD C hU hp c Φ]
  congr 1
  apply Finset.sum_congr rfl
  intro S hS
  have he := (Finset.mem_powersetCard.mp hS).2
  have hh := higherBand_subset_matrix_actual (D := D) lam hlam L T hL hT fine S
    (by omega) U hU
  subst r
  rw [hh]

def singletonFirstAction {D : ℕ} (q : ℕ) (C : ℝ)
    (p : Fin n → ℝ) (c : HighFrameIndex d D → ℝ)
    (Φ : (HighFrameIndex d D → ℝ) → ℝ) : ℝ :=
  ∫ᵛ e, highPacketObservable ad bd C c
    (fun _ z eps => ∏ i, localDensityReset ad bd z eps p (fun _ _ => 1) i) Φ e
    ∂<•highPacketSignedMeasure (Measure.dirac ()) ad bd D 1 D q C
      (fun _ => finePairUnitMatrix d D)

end

set_option maxHeartbeats 120000 in
theorem singletonFirstAction_eq_packet {d n : ℕ}
    {ad bd : ℝ} (ha : 0 < ad) (hab : ad < bd) {D q : ℕ} {C : ℝ}
    {p : Fin n → ℝ} (hp : ∀ i, p i ∈ Icc ad bd)
    {c : HighFrameIndex d D → ℝ} {Φ : (HighFrameIndex d D → ℝ) → ℝ} :
    singletonFirstAction ad bd q C p c Φ =
      highSeparatedPacketAction (Measure.dirac ()) ad bd D 1 D q C
        (fun _ => finePairUnitMatrix d D) c
        (fun _ z eps => ∏ i, @localDensityReset _ ad bd 1 z eps p (fun _ _ => 1) i) Φ := by
  unfold singletonFirstAction
  have hb (e : HighDensityMarkIndex D 1 D) (i : Fin n) :
      |@localDensityReset _ ad bd 1 (densityPacketAtom ad bd D 1 D e).1
        (densityPacketAtom ad bd D 1 D e).2 p (fun _ _ => 1) i| ≤ bd := by
    have he := densityPacketAtom_mem ad bd hab.le D 1 D e
    have hh := @localDensityReset_mem_interval _ ad bd ha hab 1 (by norm_num) _ he.1 _ he.2 p
      (fun _ _ => 1) i (hp i) (by intro _; norm_num)
    grind
  exact highPacketSignedMeasure_factor_integral (Z := Unit) (ι := HighFrameIndex d D)
    (σ := Measure.dirac ()) ad bd (m := D) (r := 1) (D := D) (q := q) C
    (A := fun _ => finePairUnitMatrix d D) (fun _ _ => measurable_const) (integrable_const _)
    (c := c) (G := fun (_ : Unit) z eps => ∏ i, @localDensityReset _ ad bd 1 z eps p (fun _ _ => 1) i)
    (fun _ _ => measurable_const) (L := bd^n) (pow_nonneg (ha.trans hab).le n)
    (fun _ e => finite_density_product_abs_bound (ha.trans hab).le (hb e))
    (Φ := Φ) (M := finePairResponseAtomBound q C c Φ) (finePairResponseAtomBound_le q C c Φ)

section
variable {d n : ℕ} {ad bd : ℝ} (ha : 0 < ad) (hab : ad < bd) {D q : ℕ} (hD : 1 ≤ D)
  (hnD : n ≤ D) (hne : n ≠ 1) {C : ℝ}
include ha hab hD hnD hne in
theorem singletonFirstAction_zero_other_count
    {p : Fin n → ℝ} (hp : ∀ i, p i ∈ Icc ad bd)
    {c : HighFrameIndex d D → ℝ} {Φ : (HighFrameIndex d D → ℝ) → ℝ} :
    singletonFirstAction ad bd q C p c Φ = 0 := by
  rw [singletonFirstAction_eq_packet ha hab hp]
  by_cases hn : n = 0
  · subst n
    unfold highSeparatedPacketAction
    simp_rw [densityPacketAction_mul_right,
      density_packet_product_zero_of_small_count (Finset.univ : Finset (Fin 0))
        ad bd ha hab 1 D (by norm_num) hD (by simp) (by simp) p, zero_mul]
    exact integral_zero _ _
  have hh := highSeparatedPacketAction_count_selector (σ := Measure.dirac ()) ha hab D 1 D q
    (by norm_num) hD (Finset.univ : Finset (Fin n)) (by simpa using hnD)
    (by simpa using hnD) (by simpa using (show 1 ≤ n by omega)) p
    (B := fun _ : Unit => fun _ _ => (1 : ℝ)) (fun _ _ => measurable_const)
    (by intro _ _ _; norm_num) C (A := fun _ => finePairUnitMatrix d D)
    (fun _ _ => measurable_const) (integrable_const _) c Φ
  simp [*]

theorem densitySeparatedSym_one {α : Type*} [DecidableEq α] (r : ℕ)
    (S : Finset α) (hS : S.card = r) : @densitySeparatedSym _ _ r (fun _ _ => (1 : ℝ)) S = 1 := by
  rw [densitySeparatedSym_eq_permutation_average
    ((Fintype.equivFin S).trans (finCongr ((Fintype.card_coe S).trans hS))).symm]
  simp only [Finset.prod_const_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
    Fintype.card_perm, Fintype.card_fin]
  field_simp

include ha hab hD

end

variable {d n : ℕ} (ad bd lam ℓ N μ : ℝ) {D : ℕ} (M q : ℕ) (C a V η : ℝ)
  (U : Fin n → Covariate d) (p g w : Fin n → ℝ) (c : HighFrameIndex d D → ℝ)

def completeSourceSignedFirstAction
    (Φ : (HighFrameIndex d D → ℝ) → ℝ) : ℝ :=
  finePairThreeRowFirstAction ad bd ℓ N D M q C U p c Φ +
    singletonFirstAction ad bd q C p c Φ +
    ∑ i : HigherBandFamilyIndex d D M q ad bd C lam ℓ N μ,
      higherBandFirstAction ad bd lam ℓ (higherBandFamilyUpper d ℓ N μ i.val)
        (higherBandFamilyTarget i.val) (higherBandFamilyGuardDegree M i.val) q C i.val.2 U p c Φ

/-- The raw complete-source numerator subtracts the global variance
derivative once, after adding every genuine row first action. -/
def completeSourceRawNumerator
    (y : Fin n → Fin 3) : ℝ :=
  completeSourceSignedFirstAction ad bd lam ℓ N μ M q C U p c
    (fun v => highResponseProduct a V η g w (fun i => highFrameFeature (U i)) v y) -
    η^2 * (∏ i, p i) * ∑ i, (w i)^2 *
      highResponseVarianceTerm a V η g w (fun i => highFrameFeature (U i)) c y i
end

section
/-! Exact omission of zero-variation rows and positive subunit scale rows
from the actual finite signed family. A subunit interpolation target remains
zero; no zero-defect assertion is made for that source branch. -/

attribute [local instance] Classical.propDecidable

theorem centered_cardinal_measure_below_one_eq_zero {n : ℕ} {i : Fin n} {d : ℕ}
    {T : ℝ} (hT : 0 < T) (hT1 : T < 1) : centeredCardinalMeasure i d T = 0 := by
  simp only [centeredCardinalMeasure, spatialScaleMeasure,
    spatial_scale_domain_empty_below_one i hT hT1, Measure.restrict_empty, Measure.zero_prod]

variable {d r m D M q : ℕ} (a b C lam ell N mu : ℝ) (hell : 1 ≤ ell)
  (hnu : ∀ j : Fin (D-2), 0 < higherBandTargetScale d (j.val+3) N mu)
  (hFine : ∀ j : Fin (D-2), ell < higherBandTargetScale d (j.val+3) N mu → j.val+3 ≤ M)
  (F : (i : Fin (D-2) × Bool) →
      HigherBandRowMark d (higherBandFamilyTarget i) (higherBandFamilyGuardDegree M i) D q i.2 → ℝ)
  (i : Fin (D-2) × Bool)

theorem higherBand_coarse_below_one_signed_zero {L T : ℝ}
    (hT : 0 < T) (hT1 : T < 1) : higherBandSignedRow d r m D q a b C lam L T false = 0 := by
  have cardinal_separated_measure_below_one_eq_zero :
      cardinalSeparatedMeasure d r T = 0 := by
    unfold cardinalSeparatedMeasure
    simp_rw [centered_cardinal_measure_below_one_eq_zero hT hT1, Measure.map_zero]
    exact Finset.sum_const_zero
  rw [higherBandSignedRow, higherBandCarrierMeasure,
    cardinal_separated_measure_below_one_eq_zero, highPacketSignedMeasure, Measure.zero_prod]
  ext1 s hs
  rw [withDensityᵥ_apply (by simp : Integrable _ (0 : Measure _)) hs]
  simp

def higherBandFamilyRowIntegral : ℝ :=
  ∫ᵛ e, F i e ∂<•higherBandSignedRow d (higherBandFamilyTarget i) (higherBandFamilyGuardDegree M i) D q
    a b C lam ell (higherBandFamilyUpper d ell N mu i) i.2

def higherBandPhysicalIntegral : ℝ :=
  if i.2 = true then
    if ell < higherBandTargetScale d (higherBandFamilyTarget i) N mu then
      higherBandFamilyRowIntegral a b C lam ell N mu F i else 0
  else higherBandFamilyRowIntegral a b C lam ell N mu F i

theorem higherBandPhysicalIntegral_selected
    (hi : HigherBandFamilySelected d D M q a b C lam ell N mu i) :
    higherBandPhysicalIntegral a b C lam ell N mu F i =
      higherBandFamilyRowIntegral a b C lam ell N mu F i := by
  unfold higherBandPhysicalIntegral
  by_cases hf : i.2 = true
  · rw [ite_eq_left hf, ite_eq_left (hi.2.1 hf)]
  simp [*]

include hell hnu hFine

theorem higherBandPhysicalIntegral_unselected_zero
    (hi : ¬HigherBandFamilySelected d D M q a b C lam ell N mu i) :
    higherBandPhysicalIntegral a b C lam ell N mu F i = 0 := by
  rcases i with ⟨j, fine⟩
  cases fine
  · simp only [higherBandPhysicalIntegral, Bool.false_eq_true, ite_false]
    by_cases hT1 : 1 ≤ min ell (higherBandTargetScale d (j.val+3) N mu)
    · have hz : higherBandRowMass d (j.val+3) D D q a b C lam ell
          (min ell (higherBandTargetScale d (j.val+3) N mu)) false = 0 := by
        apply le_antisymm _
          (higherBandRowMass_nonneg d (j.val+3) D D q a b C lam ell false)
        apply le_of_not_gt
        intro hp
        apply hi
        change (1 ≤ min ell (higherBandTargetScale d (j.val+3) N mu)) ∧
          (false = true → ell < higherBandTargetScale d (j.val+3) N mu) ∧
          j.val+3 ≤ D ∧ 0 < higherBandRowMass d (j.val+3) D D q a b C lam ell
            (min ell (higherBandTargetScale d (j.val+3) N mu)) false
        exact ⟨hT1, (by intro h; cases h), (by omega), hp⟩
      have hzero : higherBandSignedRow d (higherBandFamilyTarget (j,false))
          (higherBandFamilyGuardDegree M (j,false)) D q a b C lam ell
          (higherBandFamilyUpper d ell N mu (j,false)) false = 0 := higherBand_zero_mass_signed_zero d D D q a b C lam hT1 hz
      unfold higherBandFamilyRowIntegral
      simp [*]
    · have hzero : higherBandSignedRow d (higherBandFamilyTarget (j,false))
          (higherBandFamilyGuardDegree M (j,false)) D q a b C lam ell
          (higherBandFamilyUpper d ell N mu (j,false)) false = 0 := higherBand_coarse_below_one_signed_zero a b C lam
            (lt_min (by linarith) (hnu j)) (not_le.mp hT1)
      unfold higherBandFamilyRowIntegral
      simp [*]
  · simp only [higherBandPhysicalIntegral, ite_true, higherBandFamilyTarget]
    by_cases hactive : ell < higherBandTargetScale d (j.val+3) N mu
    · rw [ite_eq_left hactive]
      have hT1 : 1 ≤ higherBandTargetScale d (j.val+3) N mu := hell.trans hactive.le
      have hz : higherBandRowMass d (j.val+3) M D q a b C lam ell
          (higherBandTargetScale d (j.val+3) N mu) true = 0 := by
        apply le_antisymm _
          (higherBandRowMass_nonneg d (j.val+3) M D q a b C lam ell true)
        apply le_of_not_gt
        intro hp
        apply hi
        change (1 ≤ higherBandTargetScale d (j.val+3) N mu) ∧
          (true = true → ell < higherBandTargetScale d (j.val+3) N mu) ∧
          j.val+3 ≤ M ∧ 0 < higherBandRowMass d (j.val+3) M D q a b C lam ell
            (higherBandTargetScale d (j.val+3) N mu) true
        exact ⟨hT1, fun _ => hactive, hFine j hactive, hp⟩
      have hzero : higherBandSignedRow d (higherBandFamilyTarget (j,true))
          (higherBandFamilyGuardDegree M (j,true)) D q a b C lam ell
          (higherBandFamilyUpper d ell N mu (j,true)) true = 0 := higherBand_zero_mass_signed_zero d M D q a b C lam hT1 hz
      unfold higherBandFamilyRowIntegral
      rw [hzero]
      simp
    simp [*]

end

section
/-! Actual target-count evaluation and physical sum of the selected
higher signed rows. -/

attribute [local instance] Classical.propDecidable

section
variable {d n : ℕ} (ad bd lam ell N mu : ℝ) (D M q : ℕ) (C : ℝ) (hell : 1 ≤ ell)
  (hnu : ∀ j : Fin (D-2), 0 < higherBandTargetScale d (j.val+3) N mu)
  (hFine : ∀ j : Fin (D-2), ell < higherBandTargetScale d (j.val+3) N mu → j.val+3 ≤ M)
  (U : Fin n → Covariate d) (p : Fin n → ℝ) (c : HighFrameIndex d D → ℝ)
  (Φ : (HighFrameIndex d D → ℝ) → ℝ)

def higherBandPhysicalFirstAction
    (i : Fin (D-2) × Bool) : ℝ :=
  if i.2 = true then
    if ell < higherBandTargetScale d (higherBandFamilyTarget i) N mu then
      higherBandFirstAction ad bd lam ell (higherBandFamilyUpper d ell N mu i)
        (higherBandFamilyTarget i) (higherBandFamilyGuardDegree M i) q C i.2 U p c Φ else 0
  else higherBandFirstAction ad bd lam ell (higherBandFamilyUpper d ell N mu i)
    (higherBandFamilyTarget i) (higherBandFamilyGuardDegree M i) q C i.2 U p c Φ

include hell hnu hFine

theorem higherBandFamilyFirstAction_eq_physical :
    (∑ i : HigherBandFamilyIndex d D M q ad bd C lam ell N mu,
      higherBandFirstAction ad bd lam ell (higherBandFamilyUpper d ell N mu i.val)
        (higherBandFamilyTarget i.val) (higherBandFamilyGuardDegree M i.val) q C i.val.2 U p c Φ) =
      ∑ i : Fin (D-2) × Bool, higherBandPhysicalFirstAction ad bd lam ell N mu D M q C U p c Φ i := by
  let F := fun (i : Fin (D-2) × Bool)
      (e : HigherBandRowMark d (higherBandFamilyTarget i) (higherBandFamilyGuardDegree M i) D q i.2) =>
    highPacketObservable ad bd C c
      (fun ζ z eps => ∏ j, localDensityReset ad bd z eps p
        (fun j l => higherBandCarrierFactor d (higherBandFamilyTarget i) lam i.2 ζ l (U j)) j) Φ e
  classical
  exact (Finset.sum_congr_set {i | HigherBandFamilySelected d D M q ad bd C lam ell N mu i}
    (higherBandPhysicalIntegral ad bd C lam ell N mu F)
    (fun i => higherBandFamilyRowIntegral ad bd C lam ell N mu F i.val)
    (fun i hi => higherBandPhysicalIntegral_selected ad bd C lam ell N mu F i hi)
    (fun i hi => higherBandPhysicalIntegral_unselected_zero ad bd C lam ell N mu hell hnu hFine F i hi)).symm

end

variable {d n : ℕ} {ad bd : ℝ} {m D : ℕ} (h : m = n) {lam L T : ℝ} (fine : Bool)
  (U : Fin n → Covariate d) (β β' : HighFrameIndex d D)

theorem integrated_cardinal_matrix_fin_cast :
    integratedCardinalMatrix lam T (U ∘ finCongr h) β β' = integratedCardinalMatrix lam T U β β' := by
  subst n
  rfl

theorem integrated_cardinal_matrix_full_subset :
    integratedCardinalMatrix lam T (spatialSubsetConfiguration Finset.univ U) β β' =
      integratedCardinalMatrix lam T U β β' := by
  let S : Finset (Fin n) := Finset.univ
  let h : S.card = n := by simp [S]
  let τ := ((finCongr h).symm.trans
    ((finCongr (Fintype.card_coe S).symm).trans (Fintype.equivFin S).symm)).trans
    ⟨Subtype.val, (fun j => ⟨j, Finset.mem_univ j⟩),
      (by intro j; rfl), (by intro j; rfl)⟩
  have hc : spatialSubsetConfiguration S U = (U ∘ τ) ∘ finCongr h := rfl
  rw [hc, integrated_cardinal_matrix_fin_cast]
  exact integrated_cardinal_matrix_perm

theorem higherBandActualMatrix_full_subset :
    (higherBandActualMatrix lam L T fine (spatialSubsetConfiguration Finset.univ U) : HighFrameIndex d D → _ → ℝ) =
      higherBandActualMatrix lam L T fine U := by
  funext β β'
  cases fine <;> simp only [higherBandActualMatrix, Bool.false_eq_true, ite_false, ite_true,
    globalCardinalBandMatrix, integrated_cardinal_matrix_full_subset]

theorem higherBandFirstAction_target_count
    (ha : 0 < ad) (hab : ad < bd) (hlam : 0 ≤ lam) (hL : 0 < L) (hT : 1 ≤ T)
    {m D q : ℕ} (hn : 2 ≤ n) (hD : 1 ≤ D) (hnD : n ≤ D) (hnm : n ≤ m)
    {C : ℝ} {fine : Bool} {U : Fin n → Covariate d} (hU : ∀ i j, |U i j| ≤ 2)
    {p : Fin n → ℝ} (hp : ∀ i, p i ∈ Icc ad bd)
    {c : HighFrameIndex d D → ℝ} {Φ : (HighFrameIndex d D → ℝ) → ℝ} :
    higherBandFirstAction ad bd lam L T n m q C fine U p c Φ =
      (∏ i, p i) * responseMatrixAction q C (higherBandActualMatrix lam L T fine U) c Φ := by
  rw [higherBandFirstAction_actual_count_expansion ad bd lam L T ha hab hlam hL hT hn hD hnD hU hp, densityCountCoefficient_exact ad bd ha hab m (by omega) le_rfl hnm]
  have hS : (Finset.univ : Finset (Fin n)).powersetCard n = {Finset.univ} := by
    simpa using Finset.powersetCard_self (Finset.univ : Finset (Fin n))
  simp only [ite_true, hS, Finset.sum_singleton, one_mul, higherBandActualMatrix_full_subset]
end

section
/-! Count-zero, count-one and count-two identities for the complete
source, including every selected higher-target coarse/fine row. -/

attribute [local instance] Classical.propDecidable

section
variable {d n : ℕ} (ad bd lam ℓ N μ : ℝ) (ha : 0 < ad) (hab : ad < bd) {D : ℕ} (M q : ℕ)
  (hD : 1 ≤ D) (hnD : n ≤ D) (hn : n ≤ 2) (C : ℝ) (U : Fin n → Covariate d)
  (hU : ∀ i j, |U i j| ≤ 2) (p : Fin n → ℝ) (hp : ∀ i, p i ∈ Icc ad bd)
  (c : HighFrameIndex d D → ℝ) (Φ : (HighFrameIndex d D → ℝ) → ℝ)

def higherBandFamilyFirstAction : ℝ :=
  ∑ i : HigherBandFamilyIndex d D M q ad bd C lam ℓ N μ,
    higherBandFirstAction ad bd lam ℓ (higherBandFamilyUpper d ℓ N μ i.val)
      (higherBandFamilyTarget i.val) (higherBandFamilyGuardDegree M i.val) q C i.val.2 U p c Φ

include ha hab hD hnD hn hU hp in
theorem higherBandFamilyFirstAction_zero_small_count :
    higherBandFamilyFirstAction ad bd lam ℓ N μ M q C U p c Φ = 0 := by
  unfold higherBandFamilyFirstAction
  apply Finset.sum_eq_zero
  intro i _
  have hr := (higherBandFamily_target_bounds d D M q ad bd C lam ℓ N μ i).1
  exact higherBandFirstAction_zero_small_count lam ℓ ha hab i.property.1 _ q (by omega) hD hnD (by omega) C hU hp c Φ

theorem completeSourceSignedFirstAction_eq_family :
    completeSourceSignedFirstAction ad bd lam ℓ N μ M q C U p c Φ =
      finePairThreeRowFirstAction ad bd ℓ N D M q C U p c Φ +
        singletonFirstAction ad bd q C p c Φ +
        higherBandFamilyFirstAction ad bd lam ℓ N μ M q C U p c Φ := rfl

end

variable {d : ℕ} [NeZero d] (ad bd lam ℓ N μ : ℝ) (ha : 0 < ad) (hab : ad < bd)
  (hℓ : 0 ≤ ℓ) (hℓN : ℓ ≤ N) (D M q : ℕ) (hD : 1 ≤ D) (hq : 1 ≤ q) (C a V η : ℝ)

theorem singletonFirstAction_response_heat {d : ℕ}
    {ad bd : ℝ} (ha : 0 < ad) (hab : ad < bd) {D q : ℕ} (hD : 1 ≤ D) (hq : 1 ≤ q)
    {C a V η : ℝ} (hC : C ≠ 0) {U : Fin 1 → Covariate d} {p g w : Fin 1 → ℝ}
    (hp : ∀ i, p i ∈ Icc ad bd) {c : HighFrameIndex d D → ℝ} {y : Fin 1 → Fin 3} :
    singletonFirstAction ad bd q C p c
      (fun v => highResponseProduct a V η g w (fun i => highFrameFeature (U i)) v y) =
      η^2 * (∏ i, p i) * ∑ i, (w i)^2 *
        highResponseVarianceTerm a V η g w (fun i => highFrameFeature (U i)) c y i := by
  have singletonFirstAction_count_one (Φ : (HighFrameIndex d D → ℝ) → ℝ) :
      singletonFirstAction ad bd q C p c Φ =
        (∏ i, p i) * responseMatrixAction q C (finePairUnitMatrix d D) c Φ := by
    rw [singletonFirstAction_eq_packet ha hab hp]
    unfold highSeparatedPacketAction
    simp_rw [densityPacketAction_mul_right]
    have hh := density_packet_product_count_selector (Finset.univ : Finset (Fin 1))
      ad bd ha hab 1 D (by norm_num) hD (by simpa using hD)
      (by simpa using hD) p (B := fun _ _ => 1)
    have hpow : (Finset.univ : Finset (Fin 1)).powersetCard 1 = {Finset.univ} := rfl
    simp only [Finset.card_univ, Fintype.card_fin, ite_true, hpow, Finset.sum_singleton,
      densitySeparatedSym_one 1 (Finset.univ : Finset (Fin 1)) (by simp), mul_one] at hh
    simp_rw [hh]
    simp
  rw [singletonFirstAction_count_one]
  have he := high_response_matrix_heat q hq C a V η (finePairUnitMatrix d D) hC
    (finePairUnitMatrix_symmetric d D) g w (fun i => highFrameFeature (U i)) c y
    (fun _ => 1) (by
      intro i l
      have hil : i = l := Subsingleton.elim _ _
      simp only [finePairUnitMatrix_kernel, hil, ite_true])
  grind

include ha hab hD hq

omit hD hq
include hℓ hℓN

end

/-! Exact identification of every genuine ordinary fine signed packet
with the spatial all-count alias action used by the energy bounds. -/

theorem higherBandFirstAction_fine_eq_aliasRawAction {d n : ℕ}
    {ad bd lam L T : ℝ} (ha : 0 < ad) (hab : ad < bd) (hlam : 0 ≤ lam)
    (hL : 0 < L) (hT : 1 ≤ T) {r M D q : ℕ} (hr : 2 ≤ r)
    (hD : 1 ≤ D) (hnD : n ≤ D) {C a V η : ℝ}
    {U : Fin n → Covariate d} (hU : ∀ i j, |U i j| ≤ 2)
    {p g w : Fin n → ℝ} (hp : ∀ i, p i ∈ Icc ad bd)
    {c : HighFrameIndex d D → ℝ} {y : Fin n → Fin 3} :
    higherBandFirstAction ad bd lam L T r M q C true U p c
      (fun v => highResponseProduct a V η g w (fun i => highFrameFeature (U i)) v y) =
      ordinaryFineAliasRawAction ad bd lam L T M r q C a V η U p g w c y := by
  rw [higherBandFirstAction_actual_count_expansion ad bd lam L T ha hab hlam hL hT hr hD hnD hU hp]
  rfl

section
/-! Exact matched-target and ordinary-fine-alias decomposition of the
actual selected higher family. -/

attribute [local instance] Classical.propDecidable

section Matrix
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
theorem responseMatrixAction_matrix_zero (q : ℕ) (C : ℝ)
    (c : ι → ℝ) (Φ : (ι → ℝ) → ℝ) : responseMatrixAction q C (fun _ _ => 0) c Φ = 0 := by
  simp [responseMatrixAction, covarianceAction, covarianceWeight]
end Matrix

section
variable {d n : ℕ} (ad bd lam ell N mu : ℝ) (r M D q : ℕ) (C : ℝ)
  (U : Fin n → Covariate d) (p : Fin n → ℝ) (c : HighFrameIndex d D → ℝ)
  (Φ : (HighFrameIndex d D → ℝ) → ℝ)

variable {D}

def higherBandCoarseFirstAction : ℝ :=
  higherBandFirstAction ad bd lam ell (min ell (higherBandTargetScale d r N mu)) r D q C false U p c Φ

def higherBandFineFirstAction : ℝ :=
  if ell < higherBandTargetScale d r N mu then
    higherBandFirstAction ad bd lam ell (higherBandTargetScale d r N mu) r M q C true U p c Φ else 0

end

variable {d n : ℕ} {ad bd lam ell N mu : ℝ} (ha : 0 < ad) (hab : ad < bd) (hlam : 0 ≤ lam)
  (D M q : ℕ) (C : ℝ) (hell : 1 ≤ ell)
include hell

omit hell
include ha hab

theorem higherBandCoarseFirstAction_zero_other_count
    (hell : 0 < ell)
    {r D q : ℕ} (hr : 1 ≤ r) (hD : 1 ≤ D) (hnD : n ≤ D) (hne : n ≠ r)
    (hnu : 0 < higherBandTargetScale d r N mu) {C : ℝ}
    {U : Fin n → Covariate d} (hU : ∀ i j, |U i j| ≤ 2)
    {p : Fin n → ℝ} (hp : ∀ i, p i ∈ Icc ad bd)
    {c : HighFrameIndex d D → ℝ} {Φ : (HighFrameIndex d D → ℝ) → ℝ} :
    higherBandCoarseFirstAction ad bd lam ell N mu r q C U p c Φ = 0 := by
  unfold higherBandCoarseFirstAction
  by_cases hT : 1 ≤ min ell (higherBandTargetScale d r N mu)
  · exact higherBandFirstAction_zero_other_count lam ell ha hab hT D q hr hD hnD hnD hne C hU hp c Φ
  · unfold higherBandFirstAction
    rw [higherBand_coarse_below_one_signed_zero ad bd C lam (lt_min hell hnu) (not_le.mp hT)]
    simp

include hell

include hlam

/-- The selected genuine higher family is exactly its matched full target
plus ordinary fine rows with strictly smaller target counts. -/
theorem higherBandFamilyFirstAction_matched_and_fine_below
    {D M q : ℕ} (hn : 3 ≤ n) (hnD : n ≤ D)
    (hnu : ∀ j : Fin (D-2), 0 < higherBandTargetScale d (j.val+3) N mu)
    (hFine : ∀ j : Fin (D-2), ell < higherBandTargetScale d (j.val+3) N mu → j.val+3 ≤ M)
    {C : ℝ} {U : Fin n → Covariate d} (hU : ∀ i j, |U i j| ≤ 2)
    {p : Fin n → ℝ} (hp : ∀ i, p i ∈ Icc ad bd)
    {c : HighFrameIndex d D → ℝ} (Φ : (HighFrameIndex d D → ℝ) → ℝ) :
    higherBandFamilyFirstAction ad bd lam ell N mu M q C U p c Φ =
      (∏ i, p i) * responseMatrixAction q C (integratedCardinalMatrix lam (higherBandTargetScale d n N mu) U) c Φ +
      ∑ j : Fin (D-2), if j.val+3 < n then
        higherBandFineFirstAction ad bd lam ell N mu (j.val+3) M q C U p c Φ else 0 := by
  have hD : 1 ≤ D := by omega
  have hell0 : 0 < ell := by linarith
  let b : Fin (D-2) := ⟨n-3, by omega⟩
  have hb : b.val+3 = n := by grind
  have hcSum : (∑ j : Fin (D-2), higherBandCoarseFirstAction ad bd lam ell N mu (j.val+3) q C U p c Φ) =
      higherBandCoarseFirstAction ad bd lam ell N mu n q C U p c Φ := by
    calc
      _ = higherBandCoarseFirstAction ad bd lam ell N mu (b.val+3) q C U p c Φ := by
        apply Finset.sum_eq_single b
        · intro j _ hj
          refine higherBandCoarseFirstAction_zero_other_count ha hab hell0 (by omega) hD hnD ?_ (hnu j) hU hp
          intro h
          apply hj
          apply Fin.ext
          dsimp [b]
          omega
        simp
      _ = _ := by rw [hb]
  have hfPoint (j : Fin (D-2)) :
      higherBandFineFirstAction ad bd lam ell N mu (j.val+3) M q C U p c Φ =
        (if j = b then higherBandFineFirstAction ad bd lam ell N mu n M q C U p c Φ else 0) +
        (if j.val+3 < n then higherBandFineFirstAction ad bd lam ell N mu (j.val+3) M q C U p c Φ else 0) := by
    by_cases hj : j = b
    · simp [*]
    · by_cases hlt : j.val+3 < n
      · simp [*]
      · have hz : higherBandFineFirstAction ad bd lam ell N mu (j.val+3) M q C U p c Φ = 0 := by
          unfold higherBandFineFirstAction
          split_ifs with hactive
          · refine higherBandFirstAction_zero_small_count lam ell ha hab (hell.trans hactive.le) M q (by omega) hD hnD ?_ C hU hp c Φ
            omega
          rfl
        simp [*]
  have hfSum : (∑ j : Fin (D-2), higherBandFineFirstAction ad bd lam ell N mu (j.val+3) M q C U p c Φ) =
      higherBandFineFirstAction ad bd lam ell N mu n M q C U p c Φ +
      ∑ j : Fin (D-2), if j.val+3 < n then
        higherBandFineFirstAction ad bd lam ell N mu (j.val+3) M q C U p c Φ else 0 := by
    apply Eq.trans (Finset.sum_congr rfl (fun j _ => hfPoint j))
    rw [Finset.sum_add_distrib]; simp
  have hnupos : 0 < higherBandTargetScale d n N mu := by simpa only [hb] using hnu b
  have hFineN : ell < higherBandTargetScale d n N mu → n ≤ M := by simpa only [hb] using hFine b
  have higherBandFamilyFirstAction_coarse_fine :
      higherBandFamilyFirstAction ad bd lam ell N mu M q C U p c Φ =
        (∑ j : Fin (D-2), higherBandCoarseFirstAction ad bd lam ell N mu (j.val+3) q C U p c Φ) +
        (∑ j : Fin (D-2), higherBandFineFirstAction ad bd lam ell N mu (j.val+3) M q C U p c Φ) := by
    rw [higherBandFamilyFirstAction, higherBandFamilyFirstAction_eq_physical ad bd lam ell N mu D M q C hell hnu
      hFine U p c Φ,
      Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, higherBandPhysicalFirstAction, higherBandFamilyTarget,
      higherBandFamilyUpper, higherBandFamilyGuardDegree, Bool.false_eq_true, ite_false, ite_true,
      higherBandCoarseFirstAction, higherBandFineFirstAction, Finset.sum_add_distrib]
    ring
  have higherBand_matched_coarse_fine :
      higherBandCoarseFirstAction ad bd lam ell N mu n q C U p c Φ +
        higherBandFineFirstAction ad bd lam ell N mu n M q C U p c Φ =
        (∏ i, p i) * responseMatrixAction q C (integratedCardinalMatrix lam (higherBandTargetScale d n N mu) U) c
          Φ := by
    have hell0 : 0 < ell := by linarith
    by_cases hT : 1 ≤ higherBandTargetScale d n N mu
    · unfold higherBandCoarseFirstAction higherBandFineFirstAction
      rw [higherBandFirstAction_target_count
          ha hab hlam hell0 (le_min hell hT) (by omega) hD hnD hnD hU hp]
      by_cases hactive : ell < higherBandTargetScale d n N mu
      · rw [ite_eq_left hactive, higherBandFirstAction_target_count ha hab hlam hell0 hT (by omega) hD hnD (hFineN hactive) hU hp]
        simp only [higherBandActualMatrix, Bool.false_eq_true, ite_false, ite_true,
          min_eq_left hactive.le, globalCardinalBandMatrix]
        rw [← mul_add, ← responseMatrixAction_matrix_add]
        congr 2
        funext i j
        unfold globalCardinalBandMatrix
        ring
      · rw [ite_eq_right hactive]
        simp only [higherBandActualMatrix, Bool.false_eq_true, ite_false, min_eq_right (le_of_not_gt hactive),
          add_zero]
    · unfold higherBandCoarseFirstAction higherBandFineFirstAction higherBandFirstAction
      rw [higherBand_coarse_below_one_signed_zero ad bd C lam (lt_min hell0 hnupos)
        (by order)]
      rw [ite_eq_right (by linarith)]
      simp only [VectorMeasure.integral_zero_vectorMeasure, add_zero]
      have hmat : (integratedCardinalMatrix lam (higherBandTargetScale d n N mu) U : HighFrameIndex d D → _ → ℝ) =
          fun _ _ => 0 := by
        funext i j
        exact integrated_cardinal_matrix_below_one_eq_zero ⟨0, by omega⟩ hnupos (not_le.mp hT) i j
      rw [hmat, responseMatrixAction_matrix_zero, mul_zero]
  rw [higherBandFamilyFirstAction_coarse_fine, hcSum, hfSum,
    ← add_assoc, higherBand_matched_coarse_fine]
end

section
/-! Exact finite-target reindexing and full-response ordinary-fine-alias
identification for the genuine selected higher family. -/

attribute [local instance] Classical.propDecidable

theorem higherBand_alias_index_sum_eq {d D n : ℕ} {ell N mu : ℝ} (A : ℕ → ℝ) :
    (∑ j : Fin (D-2), if j.val+3 < n then
      (if ell < higherBandTargetScale d (j.val+3) N mu then A (j.val+3) else 0) else 0) =
      ∑ r ∈ (ordinaryFineAliasTargetSet d D ell N mu).filter (fun r => r<n), A r := by
  classical
  have hi (j : Fin (D-2)) :
      (if j.val+3 < n then (if ell < higherBandTargetScale d (j.val+3) N mu then A (j.val+3) else 0) else 0) =
      if j.val+3 < n ∧ ell < higherBandTargetScale d (j.val+3) N mu then A (j.val+3) else 0 := by
    by_cases hn : j.val+3 < n <;> by_cases ha : ell < higherBandTargetScale d (j.val+3) N mu <;> simp [hn,ha]
  simp_rw [hi]
  rw [← Finset.sum_filter]
  apply Finset.sum_bij (fun j _ => j.val+3)
  · intro j hj
    have hg := (Finset.mem_filter.mp hj).2
    apply Finset.mem_filter.mpr
    constructor
    · apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_range.mpr (by omega), by omega, hg.2⟩
    · exact hg.1
  · intro j hj j' hj' he
    apply Fin.ext
    omega
  · intro r hr
    have hr' := Finset.mem_filter.mp hr
    have hI := Finset.mem_filter.mp hr'.1
    have hrd := Finset.mem_range.mp hI.1
    let j : Fin (D-2) := ⟨r-3, by omega⟩
    have hj : j.val+3 = r := by dsimp [j]; omega
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, by simpa only [hj] using And.intro hr'.2 hI.2.2⟩, hj⟩
  simp

variable {d n F : ℕ} {ad bd lam ell N mu : ℝ} (ha : 0 < ad) (hab : ad < bd)
  (hlam : 0 ≤ lam) (hell : 1 ≤ ell) {D M q : ℕ} (hnM : n ≤ M) (hn : 3 ≤ n) (hnD : n ≤ D)
  (hnu : ∀ j : Fin (D-2), 0 < higherBandTargetScale d (j.val+3) N mu)
  (hFine : ∀ j : Fin (D-2), ell < higherBandTargetScale d (j.val+3) N mu → j.val+3 ≤ M)
  {C a V eta : ℝ} {U : Fin n → Covariate d} (hU : ∀ i j, |U i j| ≤ 2) {p g w : Fin n → ℝ}
  (hp : ∀ i, p i ∈ Icc ad bd) {c : HighFrameIndex d D → ℝ} {y : Fin n → Fin 3}
include ha hab hlam hell hn hnD hnu hFine hU hp

theorem higherBandFamilyFirstAction_matched_and_alias_raw :
    higherBandFamilyFirstAction ad bd lam ell N mu M q C U p c
      (fun v => highResponseProduct a V eta g w (fun i => highFrameFeature (U i)) v y) =
      (∏ i, p i) * responseMatrixAction q C (integratedCardinalMatrix lam (higherBandTargetScale d n N mu) U) c
        (fun v => highResponseProduct a V eta g w (fun i => highFrameFeature (U i)) v y) +
      ordinaryFineAliasFamilyRawAction ((ordinaryFineAliasTargetSet d D ell N mu).filter (fun r => r<n))
        ad bd lam ell (fun r => higherBandTargetScale d r N mu) M q C a V eta U p g w c y := by
  have higherBandFine_below_eq_alias_family :
      (∑ j : Fin (D-2), if j.val+3 < n then
        higherBandFineFirstAction ad bd lam ell N mu (j.val+3) M q C U p c
          (fun v => highResponseProduct a V eta g w (fun i => highFrameFeature (U i)) v y) else 0) =
        ordinaryFineAliasFamilyRawAction ((ordinaryFineAliasTargetSet d D ell N mu).filter (fun r => r<n))
          ad bd lam ell (fun r => higherBandTargetScale d r N mu) M q C a V eta U p g w c y := by
    unfold higherBandFineFirstAction
    have he : (∑ j : Fin (D-2), if j.val+3 < n then
        (if ell < higherBandTargetScale d (j.val+3) N mu then
          higherBandFirstAction ad bd lam ell (higherBandTargetScale d (j.val+3) N mu) (j.val+3) M q C true U p c
            (fun v => highResponseProduct a V eta g w (fun i => highFrameFeature (U i)) v y) else 0) else 0) =
        ∑ j : Fin (D-2), if j.val+3 < n then
          (if ell < higherBandTargetScale d (j.val+3) N mu then
            ordinaryFineAliasRawAction ad bd lam ell (higherBandTargetScale d (j.val+3) N mu)
              M (j.val+3) q C a V eta U p g w c y else 0) else 0 := by
      apply Finset.sum_congr rfl
      intro j _
      split_ifs with hn ha'
      · exact higherBandFirstAction_fine_eq_aliasRawAction ha hab hlam (by linarith)
          (hell.trans ha'.le) (by omega) (by omega) hnD hU hp
      · rfl
      rfl
    rw [he]
    exact higherBand_alias_index_sum_eq
      (fun r => ordinaryFineAliasRawAction ad bd lam ell (higherBandTargetScale d r N mu) M r q C a V eta U p g w c
        y)
  rw [higherBandFamilyFirstAction_matched_and_fine_below ha hab hlam hell hn hnD hnu hFine hU hp,
    higherBandFine_below_eq_alias_family]

omit hlam hell hn hnD hnu hFine hU hp
include hnM

omit ha hab hnM

include ha hab hlam hell hn hnD hnu hFine hU hp

/-- Before M the ordinary fine aliases cancel exactly. Beyond M every
active fine target is strictly below the observed count, and its actual
signed action is precisely the full alias family used by the energy theorem. -/
theorem higherBandFamilyFirstAction_matched_and_full_fine_alias :
    higherBandFamilyFirstAction ad bd lam ell N mu M q C U p c
      (fun v => highResponseProduct a V eta g w (fun i => highFrameFeature (U i)) v y) =
      (∏ i, p i) * responseMatrixAction q C (integratedCardinalMatrix lam (higherBandTargetScale d n N mu) U) c
        (fun v => highResponseProduct a V eta g w (fun i => highFrameFeature (U i)) v y) +
      (if M<n then ordinaryFineAliasFamilyRawAction (ordinaryFineAliasTargetSet d D ell N mu)
        ad bd lam ell (fun r => higherBandTargetScale d r N mu) M q C a V eta U p g w c y else 0) := by
  rw [higherBandFamilyFirstAction_matched_and_alias_raw ha hab hlam hell hn hnD
    hnu hFine hU hp]
  by_cases hnM : M<n
  · have ordinaryFineAliasTargetSet_below_eq :
        (ordinaryFineAliasTargetSet d D ell N mu).filter (fun r => r<n) = ordinaryFineAliasTargetSet d D ell N mu :=
          by
      apply Finset.filter_eq_self.mpr
      intro r hr
      have htarget := Finset.mem_filter.mp hr
      have hrd := Finset.mem_range.mp htarget.1
      let j : Fin (D-2) := ⟨r-3, by omega⟩
      have hj : j.val+3 = r := by dsimp [j]; omega
      have hm := hFine j (by simpa only [hj] using htarget.2.2)
      order
    rw [ite_eq_left hnM, ordinaryFineAliasTargetSet_below_eq]
  · have ordinaryFineAliasFamilyRawAction_below_eq_zero :
        ordinaryFineAliasFamilyRawAction ((ordinaryFineAliasTargetSet d D ell N mu).filter (fun r => r<n))
          ad bd lam ell (fun r => higherBandTargetScale d r N mu) M q C a V eta U p g w c y = 0 := by
      unfold ordinaryFineAliasFamilyRawAction
      apply Finset.sum_eq_zero
      intro r hr
      have hfilter := Finset.mem_filter.mp hr
      have htarget := Finset.mem_filter.mp hfilter.1
      unfold ordinaryFineAliasRawAction
      rw [densityCountCoefficient_exact ad bd ha hab M (by bound) hfilter.2.le (le_of_not_gt hnM), if_neg (by omega : n ≠ r),
        zero_mul]
    rw [ite_eq_right hnM, ordinaryFineAliasFamilyRawAction_below_eq_zero]
end

section
/-! The complete source's higher-count first action: ordinary pair and
singleton selectors vanish, leaving the actual higher family plus the
fine-pair alias and even field actions. -/

attribute [local instance] Classical.propDecidable

section Pair
variable {ι Z : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace ι]
  [MeasurableSingletonClass ι] [MeasurableSpace Z]

theorem ordinaryPairPacket_zero_other_count {n : ℕ} (hn : 3 ≤ n)
    {σ : Measure Z} [IsFiniteMeasure σ] {a b : ℝ} (ha : 0 < a) (hab : a < b)
    {m D q : ℕ} (hnm : n ≤ m) (hnD : n ≤ D) {C : ℝ}
    (A : Z → ι → ι → ℝ) (hA : ∀ i j, Measurable (fun ζ => A ζ i j))
    (hcost : Integrable (separatedMatrixCost A) σ) {c : ι → ℝ}
    {p : Fin n → ℝ} (hp : ∀ i, p i ∈ Icc a b) {ψ : Z → Fin n → ℝ}
    (hmψ : ∀ i, Measurable (fun ζ => ψ ζ i)) (hbψ : ∀ ζ i, |ψ ζ i| ≤ 1)
    {Φ : (ι → ℝ) → ℝ} :
    (∫ᵛ e, highPacketObservable a b C c
      (fun ζ z eps => ∏ i, localDensityReset a b z eps p (fun i _ => ψ ζ i) i) Φ e
      ∂<•highPacketSignedMeasure σ a b m 2 D q C A) = 0 := by
  rw [highPacketSignedMeasure_factor_integral a b C hA hcost
    (fun z eps => Finset.measurable_fun_prod _ (fun i _ => ordinaryPairReset_measurable hmψ)) (pow_nonneg (ha.trans hab).le n)
    (fun ζ e => finite_density_product_abs_bound (ha.trans hab).le
      (ordinaryPairReset_atom_abs_le ha hab hp (hbψ ζ))) (finePairResponseAtomBound_le q C c Φ)]
  simpa only [Finset.card_univ, Fintype.card_fin, if_neg (show n ≠ 2 by omega)] using highSeparatedPacketAction_count_selector ha hab m 2 D q
      (by omega) (by omega) (Finset.univ : Finset (Fin n)) (by simpa using hnD)
      (by simpa using hnm) (by simpa using (show 2 ≤ n by omega)) p (fun i _ => hmψ i) (fun ζ i _ => hbψ ζ i) C hA hcost c Φ

end Pair

variable {d n : ℕ} [NeZero d] {ad bd lam ℓ N μ : ℝ} (ha : 0 < ad) (hab : ad < bd)
  {D M q : ℕ} (hn : 3 ≤ n) (hnD : n ≤ D) {C a V η : ℝ} {U : Fin n → Covariate d}
  {p g w : Fin n → ℝ} (hp : ∀ i, p i ∈ Icc ad bd) {c : HighFrameIndex d D → ℝ}
include ha hab hn hnD hp

theorem completeSourceSignedFirstAction_higher
    (Φ : (HighFrameIndex d D → ℝ) → ℝ) :
    completeSourceSignedFirstAction ad bd lam ℓ N μ M q C U p c Φ =
      higherBandFamilyFirstAction ad bd lam ℓ N μ M q C U p c Φ +
        finePairPairAliasAction ad bd ℓ N M q C U p c Φ +
        finePairEvenFieldAction ad bd ℓ N M q C U p c Φ := by
  have finePairThreeRowFirstAction_higher :
      finePairThreeRowFirstAction ad bd ℓ N D M q C U p c Φ =
        finePairPairAliasAction ad bd ℓ N M q C U p c Φ +
          finePairEvenFieldAction ad bd ℓ N M q C U p c Φ := by
    have hu : finePairUnitFirstAction ad bd D q C p c Φ = 0 :=
      ordinaryPairPacket_zero_other_count hn ha hab hnD hnD
        (fun _ => finePairUnitMatrix d D) (fun _ _ => measurable_const) (integrable_const _) hp (fun _ => measurable_const) (by simp)
    have hc : finePairCoarseFirstAction ad bd ℓ D q C U p c Φ = 0 :=
      ordinaryPairPacket_zero_other_count hn ha hab hnD hnD _
        (finePairTimeMatrix_measurable d _) (finePairTimeMatrix_cost_integrable d 0 ℓ _) hp
        (fun i => (boundedHyperplaneFieldValue_section_measurable (U i)).comp measurable_snd)
        (fun ζ i => (finePairTimeFieldValue_abs ζ (U i)).le)
    rw [finePairThreeRowFirstAction, hu, hc,
      finePairFineFirstAction_alias_even_field ha hab hp]
    ring
  rw [completeSourceSignedFirstAction_eq_family,
    singletonFirstAction_zero_other_count ha hab (by omega) hnD (by omega) hp,
    finePairThreeRowFirstAction_higher]
  ring

theorem completeSourceRawNumerator_higher
    {y : Fin n → Fin 3} :
    completeSourceRawNumerator ad bd lam ℓ N μ M q C a V η U p g w c y =
      higherBandFamilyFirstAction ad bd lam ℓ N μ M q C U p c
        (fun v => highResponseProduct a V η g w (fun i => highFrameFeature (U i)) v y) +
      finePairPairAliasAction ad bd ℓ N M q C U p c
        (fun v => highResponseProduct a V η g w (fun i => highFrameFeature (U i)) v y) +
      finePairEvenFieldAction ad bd ℓ N M q C U p c
        (fun v => highResponseProduct a V η g w (fun i => highFrameFeature (U i)) v y) -
      η^2 * (∏ i, p i) * ∑ i, (w i)^2 *
        highResponseVarianceTerm a V η g w (fun i => highFrameFeature (U i)) c y i := by
  unfold completeSourceRawNumerator
  rw [completeSourceSignedFirstAction_higher ha hab hn hnD hp]
end

section
/-! Actual full higher-count source numerator and a deterministic geometric
square envelope. All signed rows are summed before the one heat correction. -/

attribute [local instance] Classical.propDecidable

theorem highCardinalRawNumerator_eq_matrix_heat {d n F : ℕ}
    {ad bd lam : ℝ} (haD : 0 < ad) (hab : ad < bd) (hlam : 0 ≤ lam)
    {T : ℝ} (hT : 1 ≤ T) {m D q : ℕ} (hn : 1 ≤ n) (hnm : n ≤ m)
    (hnD : n ≤ D) (hnF : n ≤ F) {C a V η : ℝ} (hC : C ≠ 0)
    {U : Fin n → Covariate d} (hU : ∀ i l, |U i l| ≤ 2)
    {p g w : Fin n → ℝ} (hp : ∀ i, p i ∈ Icc ad bd)
    {c : HighFrameIndex d F → ℝ} {y : Fin n → Fin 3} :
    highCardinalRawNumerator ad bd lam T m D q C a V η U p g w c y =
      (∏ i, p i)*responseMatrixAction q C (integratedCardinalMatrix lam T U) c
        (fun v => highResponseProduct a V η g w (fun i => highFrameFeature (U i)) v y) -
      η^2*(∏ i, p i)*∑ i, (w i)^2*highResponseVarianceTerm a V η g w (fun i => highFrameFeature (U i)) c y i := by
  rw [highCardinalRawNumerator_eq_alias_defect ad bd lam haD hab hlam hT hn hnm hnD hnF hC hU hp, integrated_cardinal_response_heat hnF hC hT]
  simp only [mul_sub, sub_mul, mul_one, Finset.sum_sub_distrib]
  ring

variable {d n D : ℕ} (aD bD c0 ℓ : ℝ) (hn : 3 ≤ n) (hnD : n ≤ D) (N μ : ℝ) (M R q : ℕ)
  (C a ρ η : ℝ) (U : Fin n → Covariate d)
include hn hnD in
theorem higherBandTargetScale_pos_of_physical
    (hnu : ∀ j : Fin (D-2), 0 < higherBandTargetScale d (j.val+3) N μ) :
    0 < higherBandTargetScale d n N μ := by
  let j : Fin (D-2) := ⟨n-3, by omega⟩
  have hj : j.val+3 = n := by grind
  simpa only [hj] using hnu j

def completeSourceHigherGeometryEnvelope : ℝ :=
  4*(cardinalGeometryEnvelope (F := D) q (bD-(M : ℝ)⁻¹) C a ρ η (max 1 (higherBandTargetScale d n N μ)) U +
    (if M<n then ordinaryFineAliasFamilyResponseSquareEnvelope (F := D) (ordinaryFineAliasTargetSet d D ℓ N μ)
      M R q aD bD c0 C a ρ η ℓ (fun r => higherBandTargetScale d r N μ) U else 0) +
    (if M<n then finePairAliasGeometryEnvelope (aD+(M : ℝ)⁻¹) (bD-(M : ℝ)⁻¹) ℓ N M q C a ρ η U else 0) +
    fineFieldGeometryEnvelope (aD+(M : ℝ)⁻¹) (bD-(M : ℝ)⁻¹) ℓ N M q C a ρ η U)

theorem completeSourceHigherGeometryEnvelope_nonneg :
    0 ≤ completeSourceHigherGeometryEnvelope (D := D) aD bD c0 ℓ N μ M R q C a ρ η U := by
  unfold completeSourceHigherGeometryEnvelope
  have hA :
      0 ≤ cardinalGeometryEnvelope (F := D) q (bD-(M : ℝ)⁻¹) C a ρ η (max 1 (higherBandTargetScale d n N μ)) U := by
    unfold cardinalGeometryEnvelope
    positivity
  have hB := ordinaryFineAliasFamilyResponseSquareEnvelope_nonneg (F := D) (ordinaryFineAliasTargetSet d D ℓ N μ) M R q aD bD c0 C a ρ η ℓ (fun r => higherBandTargetScale d r N μ) U
  have hP : 0 ≤ finePairAliasGeometryEnvelope (aD+(M : ℝ)⁻¹) (bD-(M : ℝ)⁻¹) ℓ N M q C a ρ η U :=
   by unfold finePairAliasGeometryEnvelope; positivity
  have hF : 0 ≤ fineFieldGeometryEnvelope (aD+(M : ℝ)⁻¹) (bD-(M : ℝ)⁻¹) ℓ N M q C a ρ η U :=
   by unfold fineFieldGeometryEnvelope; positivity
  positivity

theorem completeSourceRawNumerator_higher_square_le_geometry [NeZero d]
    {aD bD c0 ℓ N μ : ℝ} (haD : 0 < aD) (hℓ : 1 ≤ ℓ) {D M R q : ℕ}
    (hshrink : aD+(M : ℝ)⁻¹ < bD-(M : ℝ)⁻¹) (htau : shrunkDensityExponent aD bD M ≤ c0)
    (hn : 3 ≤ n) (hnD : n ≤ D) (hq : 1 ≤ q)
    (hnu : ∀ j : Fin (D-2), 0 < higherBandTargetScale d (j.val+3) N μ)
    (hFine : ∀ j : Fin (D-2), ℓ < higherBandTargetScale d (j.val+3) N μ → j.val+3 ≤ M)
    (hI : ∀ r ∈ ordinaryFineAliasTargetSet d D ℓ N μ, 1 ≤ r ∧ r ≤ R)
    {C a V η ρ : ℝ} (hC : 1 ≤ C) (ha : 0 < a) (hη : 0 ≤ η) (hρ : 0 ≤ ρ) (hηρ : η ≤ ρ/2)
    {U : Fin n → Covariate d} (hU : ∀ i l, |U i l| ≤ 2)
    (p g w : Fin n → ℝ) (hpD : ∀ i, p i ∈ Icc (aD+(M : ℝ)⁻¹) (bD-(M : ℝ)⁻¹))
    (hg : ∀ i, |g i| ≤ ρ/2) (hw : ∀ i, |w i| ≤ 1) {c : HighFrameIndex d D → ℝ}
    (hc : ∑ γ, |c γ| ≤ C⁻¹) (hp : ∀ f : ℝ, |f| ≤ ρ → ∀ u, 0 ≤ ternaryMass a f V u) :
    (∑ y : Fin n → Fin 3, completeSourceRawNumerator (aD+(M : ℝ)⁻¹) (bD-(M : ℝ)⁻¹)
      (spatialInterpolationLambda d) ℓ N μ M q C a V η U p g w c y^2) ≤
      completeSourceHigherGeometryEnvelope (D := D) aD bD c0 ℓ N μ M R q C a ρ η U := by
  let ad := aD+(M : ℝ)⁻¹
  let bd := bD-(M : ℝ)⁻¹
  have had : 0 < ad := by positivity
  have hlam : 0 ≤ spatialInterpolationLambda d := by unfold spatialInterpolationLambda; positivity
  let A := fun y => highCardinalRawNumerator ad bd (spatialInterpolationLambda d)
    (max 1 (higherBandTargetScale d n N μ)) D D q C a V η U p g w c y
  let B := fun y => if M<n then ordinaryFineAliasFamilyRawAction (ordinaryFineAliasTargetSet d D ℓ N μ)
    ad bd (spatialInterpolationLambda d) ℓ (fun r => higherBandTargetScale d r N μ) M q C a V η U p g w c y else 0
  let P := fun y => if M<n then finePairPairAliasAction ad bd ℓ N M q C U p c
    (fun v => highResponseProduct a V η g w (fun i => highFrameFeature (U i)) v y) else 0
  let F := fun y => finePairEvenFieldAction ad bd ℓ N M q C U p c
    (fun v => highResponseProduct a V η g w (fun i => highFrameFeature (U i)) v y)
  have hA := highCardinalRawNumerator_sum_square_le_geometry (T := max 1 (higherBandTargetScale d n N μ)) bd had hshrink (le_max_left _ _)
    (by omega) hnD hnD hnD hq hC ha hη hρ hηρ hU hpD hg hw hc hp
  have hB : (∑ y, B y^2) ≤ (if M<n then ordinaryFineAliasFamilyResponseSquareEnvelope (F := D)
      (ordinaryFineAliasTargetSet d D ℓ N μ) M R q aD bD c0 C a ρ η ℓ (fun r => higherBandTargetScale d r N μ) U else 0) := by
    by_cases hMn : M<n
    · simp only [B, if_pos hMn]
      let H := ∑ r ∈ (ordinaryFineAliasTargetSet d D ℓ N μ), ordinaryFineAliasAmplitudeFactor n M R q aD bD c0 C a ρ η *
        ordinaryFineAliasGeometryKernel (F := D) r ℓ ((fun r => (higherBandTargetScale d r N μ)) r) U
      have hb (y : Fin n → Fin 3) :
          |ordinaryFineAliasFamilyRawAction (ordinaryFineAliasTargetSet d D ℓ N μ) (aD+(M : ℝ)⁻¹) (bD-(M : ℝ)⁻¹)
            (spatialInterpolationLambda d) ℓ (fun r => (higherBandTargetScale d r N μ)) M q C a V η U ((fun _ =>
              p) y) ((fun _ => g) y) ((fun _ => w) y) ((fun _ => c) y) y| ≤ H := by
        apply (Finset.abs_sum_le_sum_abs _ (ordinaryFineAliasTargetSet d D ℓ N μ)).trans
        exact Finset.sum_le_sum (fun r hr =>
          ordinaryFineAliasRawAction_abs_bound_of_chart
            haD hshrink htau (hI r hr).1 (hI r hr).2 (by omega) hC ha hη hρ hηρ hU ((fun _ => hpD) y) ((fun _ => hg) y) ((fun _ =>
              hw) y) ((fun _ => hc) y) hp)
      have hs := Finset.sum_le_sum (fun y (_ : y ∈ (Finset.univ : Finset (Fin n → Fin 3))) => by
        simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) ((abs_nonneg _).trans (hb y))).mpr (hb y))
      simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, ordinaryFineAliasFamilyResponseSquareEnvelope, H] using hs
    · simp [B, hMn]
  have hP : (∑ y, P y^2) ≤ (if M<n then finePairAliasGeometryEnvelope ad bd ℓ N M q C a ρ η U else 0) := by
    by_cases hMn : M<n
    · simp only [P, if_pos hMn]
      let K := finePairDensityCoefficientBudget ad bd M n *
        (finePairResponseActionBudget d q C a ρ*(n : ℝ)^2*η^2)
      let s := (Finset.univ : Finset (Fin n)).powersetCard 2
      let Z := ∑ S ∈ s, |finePairTimeSubsetMoment ℓ N U S|
      have hy (y : Fin n → Fin 3) : finePairPairAliasAction ad bd ℓ N M q C U p c
          (fun v => highResponseProduct a V η g w (fun i => highFrameFeature (U i)) v y)^2 ≤ K^2*Z^2 := by
        have h := finePairPairAliasAction_abs_bound_of_chart ad bd ℓ N had hshrink M q (by omega) hC ha hη
          hρ hηρ hU hpD y hc hg hw hp
        have he : (∑ S ∈ (Finset.univ : Finset (Fin n)).powerset,
            if S.card = 2 then |finePairTimeSubsetMoment ℓ N U S| else 0) = Z := by
          dsimp [Z, s]
          rw [Finset.powersetCard_eq_filter, Finset.sum_filter]
        rw [he] at h
        change |_| ≤ K*Z at h
        simpa only [sq_abs, mul_pow] using (sq_le_sq₀ (abs_nonneg _) ((abs_nonneg _).trans h)).mpr h
      exact (Finset.sum_le_sum (s := Finset.univ) (fun y _ => hy y)).trans_eq (by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
          nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
        unfold finePairAliasGeometryEnvelope
        ring)
    grind
  have hF := finePairEvenFieldAction_sum_square_le_geometry ad bd ℓ N had hshrink M q (by omega)
    hC ha hη hρ hηρ hU hpD hc hg hw hp
  have hb (y : Fin n → Fin 3) : completeSourceRawNumerator ad bd (spatialInterpolationLambda d) ℓ N μ M q C a V η U p g w c y^2 ≤ 4*(A y^2+B y^2+P y^2+F y^2) := by
    let lam := spatialInterpolationLambda d
    have completeSourceRawNumerator_higher_components :
        completeSourceRawNumerator ad bd lam ℓ N μ M q C a V η U p g w c y =
          highCardinalRawNumerator ad bd lam (max 1 (higherBandTargetScale d n N μ)) D D q C a V η U p g w c y +
          (if M<n then ordinaryFineAliasFamilyRawAction (ordinaryFineAliasTargetSet d D ℓ N μ)
            ad bd lam ℓ (fun r => higherBandTargetScale d r N μ) M q C a V η U p g w c y else 0) +
          (if M<n then finePairPairAliasAction ad bd ℓ N M q C U p c
            (fun v => highResponseProduct a V η g w (fun i => highFrameFeature (U i)) v y) else 0) +
          finePairEvenFieldAction ad bd ℓ N M q C U p c
            (fun v => highResponseProduct a V η g w (fun i => highFrameFeature (U i)) v y) := by
      have hmat : integratedCardinalMatrix (D := D) lam (max 1 (higherBandTargetScale d n N μ)) U =
          integratedCardinalMatrix lam (higherBandTargetScale d n N μ) U := by
        funext γ δ
        exact integrated_cardinal_matrix_max_one (by omega)
          (higherBandTargetScale_pos_of_physical hn hnD N μ hnu) γ δ
      rw [completeSourceRawNumerator_higher had hshrink hn hnD hpD,
        higherBandFamilyFirstAction_matched_and_full_fine_alias had hshrink hlam hℓ hn hnD hnu
          hFine hU hpD,
        highCardinalRawNumerator_eq_matrix_heat had hshrink hlam (le_max_left _ _)
          (by omega) hnD hnD hnD (lt_of_lt_of_le zero_lt_one hC).ne' hU hpD, hmat]
      by_cases hnM : M<n
      · grind
      · rw [if_neg hnM, finePairPairAliasAction_zero_selected_count ad bd ℓ N had hshrink M q hn
        (le_of_not_gt hnM) C U p c]
        grind
    rw [completeSourceRawNumerator_higher_components]
    change (A y+B y+P y+F y)^2 ≤ _
    nlinarith only [sq_nonneg (A y-B y), sq_nonneg (P y-F y), sq_nonneg (A y+B y-P y-F y)]
  have h := Finset.sum_le_sum (s := Finset.univ) (fun y _ => hb y)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at h
  exact h.trans (by
    unfold completeSourceHigherGeometryEnvelope
    gcongr)

theorem ordinaryFineAliasFamilyResponseSquareEnvelope_integrable {F : ℕ}
    (hd : 5 ≤ d) {I : Finset ℕ} (M R q : ℕ) (ad bd c0 C a ρ η L : ℝ)
    {T : ℕ → ℝ} (hL : 1 ≤ L) (hI : ∀ r ∈ I, 2 ≤ r ∧ L ≤ T r) :
    Integrable (ordinaryFineAliasFamilyResponseSquareEnvelope (d := d) (n := n) (F := F)
      I M R q ad bd c0 C a ρ η L T) (fullSpatialPatchDesign d n) := by
  let f := fun r (U : Fin n → Covariate d) => ordinaryFineAliasAmplitudeFactor n M R q ad bd c0 C a ρ η *
    ordinaryFineAliasGeometryKernel (F := F) r L (T r) U
  have hm (r) (hr : r ∈ I) : Measurable (f r) :=
    (ordinaryFineAliasGeometryKernel_measurable r hL (hL.trans (hI r hr).2)).const_mul _
  have hi (r) (hr : r ∈ I) : Integrable (fun U => f r U^2) (fullSpatialPatchDesign d n) := by
    convert (ordinaryFineAliasKernel_sum_square_integrable_and_le (F := F) (n := n)
        hd (hI r hr).1 hL (hL.trans (hI r hr).2) (hI r hr).2).1.const_mul
          ((ordinaryFineAliasAmplitudeFactor n M R q ad bd c0 C a ρ η)^2) using 1
    funext U
    dsimp [f, ordinaryFineAliasGeometryKernel]
    ring
  have hs : Integrable (fun U => (∑ r ∈ I, f r U)^2) (fullSpatialPatchDesign d n) := by
    apply (finite_sum_abs_square_integrable hm hi).mono' ((Finset.measurable_sum I hm).pow_const 2).aestronglyMeasurable
    apply Filter.Eventually.of_forall
    intro U
    simpa only [Real.norm_eq_abs, abs_sq, sq_abs] using
      (sq_le_sq₀ (abs_nonneg _) (Finset.sum_nonneg (fun _ _ => abs_nonneg _))).mpr
        (Finset.abs_sum_le_sum_abs (fun r => f r U) I)
  exact hs.const_mul ((3 : ℝ)^n)

end

end NearlyMinimax
