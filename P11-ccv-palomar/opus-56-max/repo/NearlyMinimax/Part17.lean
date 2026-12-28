module

public import Mathlib
public import NearlyMinimax.PaperGoals
public import NearlyMinimax.Part02
public import NearlyMinimax.Part10
public import NearlyMinimax.Part12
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
def higherBandFirstAction (ad bd lam L T r m D q C fine) (U : Fin n → Covariate d) (p c Φ) :=
  ∫ᵛ e, highPacketObservable ad bd m r D q C c
    (fun ζ z eps => ∏ i, localDensityReset ad bd r z eps p
      (fun i l => higherBandCarrierFactor d r lam fine ζ l (U i)) i) Φ e
    ∂<•higherBandSignedRow d r m D q ad bd C lam L T fine

theorem higherBandFirstAction_count_expansion
    (ad bd lam L T) (ha : 0 < ad) (hab : ad < bd) (hT : 1 ≤ T)
    (r m D q) (hr : 1 ≤ r) (hD : 1 ≤ D) (hnD : n ≤ D)
    (C fine U) (hU : ∀ i j, |U i j| ≤ 2)
    (p) (hp : ∀ i, p i ∈ Icc ad bd)
    (c Φ) :
    higherBandFirstAction ad bd lam L T r m D q C fine U p c Φ =
      densityCountCoefficient ad bd m r n *
        ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard r, (∏ i ∈ S, p i) *
          responseMatrixAction q C
            (separatedSubsetMatrix (higherBandCarrierMeasure d r L T fine) r
              (fun ζ i l => higherBandCarrierFactor d r lam fine ζ l (U i))
              (higherBandCarrierAmplitude d r D lam fine) S) c Φ := by
  rw [(by
    letI := higherBandCarrierMeasure_finite d r L T hT fine
    have hm i l :
        Measurable fun ζ => higherBandCarrierFactor d r lam fine ζ l (U i) :=
      (higherBandCarrierFactor_joint_measurable d r lam fine l).comp
        (measurable_id.prodMk measurable_const)
    have hG z eps : Measurable
        fun ζ => ∏ i, localDensityReset ad bd r z eps p
          (fun i l => higherBandCarrierFactor d r lam fine ζ l (U i)) i := by
      unfold localDensityReset
      fun_prop
    have hb ζ e
        i : |localDensityReset ad bd r
          (densityPacketAtom ad bd m r D e).1 (densityPacketAtom ad bd m r D e).2 p
          (fun i l => higherBandCarrierFactor d r lam fine ζ l (U i)) i| ≤ bd := by
      have he := densityPacketAtom_mem ad bd hab.le m r D e
      have hh := localDensityReset_mem_interval ad bd ha hab r hr _ he.1 _ he.2 p
        (fun i l => higherBandCarrierFactor d r lam fine ζ l (U i)) i (hp i)
        fun l => higherBandCarrierFactor_bound d r lam fine ζ l _ (hU i)
      grind
    exact highPacketSignedMeasure_factor_integral _ ad bd m r D q C _
      (higherBandCarrierAmplitude_measurable d r D lam fine)
      (higherBandCarrierAmplitude_cost_integrable d r D lam L T hT fine)
      c _ hG _ (pow_nonneg (by linarith) n)
      (fun ζ e => finite_density_product_abs_bound _ bd (by linarith) (hb ζ e))
      Φ _ (finePairResponseAtomBound_le q C c Φ) : higherBandFirstAction ad bd lam L T r m D q C fine U p c Φ =
    highSeparatedPacketAction (higherBandCarrierMeasure d r L T fine)
      ad bd m r D q C (higherBandCarrierAmplitude d r D lam fine) c
      (fun ζ z eps => ∏ i, localDensityReset ad bd r z eps p
        (fun i l => higherBandCarrierFactor d r lam fine ζ l (U i)) i) Φ)]
  have hm i l :
      Measurable fun ζ => higherBandCarrierFactor d r lam fine ζ l (U i) :=
    (higherBandCarrierFactor_joint_measurable d r lam fine l).comp
      (measurable_id.prodMk measurable_const)
  simpa using
    highSeparatedPacketAction_row _ ad bd ha hab
      m r D q hr hD Finset.univ (by simp_all) p _ hm
      (fun ζ i l => higherBandCarrierFactor_bound d r lam fine ζ l _ (hU i)) C _
      (higherBandCarrierAmplitude_measurable d r D lam fine)
      (higherBandCarrierAmplitude_cost_integrable d r D lam L T hT fine) c Φ

theorem higherBandFirstAction_zero_small_count
    (ad bd lam L T) (ha : 0 < ad) (hab : ad < bd) (hT : 1 ≤ T)
    (r m D q) (hr : 1 ≤ r) (hD : 1 ≤ D) (hnD : n ≤ D) (hnr : n < r)
    (C fine U) (hU : ∀ i j, |U i j| ≤ 2)
    (p : Fin n → ℝ) (hp : ∀ i, p i ∈ Icc ad bd)
    (c) (Φ : (HighFrameIndex d D → ℝ) → ℝ) :
    higherBandFirstAction ad bd lam L T r m D q C fine U p c Φ = 0 := by
  rw [higherBandFirstAction_count_expansion ad bd lam L T ha hab hT r m D q hr hD hnD
    C fine U hU p hp c Φ]
  have he : (Finset.univ : Finset (Fin n)).powersetCard r = ∅ :=
    by simp_all
  grind

def higherBandActualMatrix (lam L T : ℝ) (fine : Bool)
    (U : Fin n → Covariate d) : HighFrameIndex d D → HighFrameIndex d D → ℝ :=
  if fine then globalCardinalBandMatrix lam L T U else integratedCardinalMatrix lam T U

theorem cardinal_density_subset_sym_eq (lam S z)
    (U : Fin n → Covariate d) :
    densitySeparatedSym S.card (fun i l => cardinalSeparatedFactor lam z l (U i)) S =
      cardinalSeparatedSymmetricFactor lam z (spatialSubsetConfiguration S U) := by
  let e :=
    ((Fintype.equivFin S).trans (finCongr (Fintype.card_coe S))).symm
  rw [densitySeparatedSym_eq_permutation_average S.card _ S e]
  congr 1
  apply Fintype.sum_equiv (Equiv.inv _)
  intro τ
  have h := Equiv.prod_comp τ
    fun l => cardinalSeparatedFactor lam z l (U (e (τ.symm l)).val)
  simp at h
  convert h using 1
  rfl

theorem higherBandFirstAction_actual_count_expansion
    (ad bd lam L T) (ha : 0 < ad) (hab : ad < bd) (hlam : 0 ≤ lam)
    (hL : 0 < L) (hT : 1 ≤ T) (r m D q) (hr : 2 ≤ r) (hD : 1 ≤ D) (hnD : n ≤ D)
    (C fine U) (hU : ∀ i j, |U i j| ≤ 2)
    (p) (hp : ∀ i, p i ∈ Icc ad bd)
    (c) (Φ : (HighFrameIndex d D → ℝ) → ℝ) :
    higherBandFirstAction ad bd lam L T r m D q C fine U p c Φ =
      densityCountCoefficient ad bd m r n *
        ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard r, (∏ i ∈ S, p i) *
          responseMatrixAction q C
            (higherBandActualMatrix lam L T fine (spatialSubsetConfiguration S U)) c Φ := by
  rw [higherBandFirstAction_count_expansion ad bd lam L T ha hab hT r m D q (by omega)
    hD hnD C fine U hU p hp c Φ]
  congr 1
  apply Finset.sum_congr rfl
  intro S hS
  have he := (Finset.mem_powersetCard.mp hS).2
  have hh : separatedSubsetMatrix (higherBandCarrierMeasure d S.card L T fine) S.card
    (fun ζ i l => higherBandCarrierFactor d S.card lam fine ζ l (U i))
    (higherBandCarrierAmplitude d S.card D lam fine) S =
    higherBandActualMatrix lam L T fine (spatialSubsetConfiguration S U) := by
    have hb : ∀ l j, |spatialSubsetConfiguration S U l j| ≤ 2 := fun l => hU _
    funext β β'
    cases fine
    have cardinal_density_subset_sym_eq (z) : densitySeparatedSym S.card (fun i l => cardinalSeparatedFactor lam z l (U i)) S =
      cardinalSeparatedSymmetricFactor lam z (spatialSubsetConfiguration S U) := by
      let e :=
        ((Fintype.equivFin S).trans (finCongr (Fintype.card_coe S))).symm
      rw [densitySeparatedSym_eq_permutation_average S.card _ S e]
      congr 1
      apply Fintype.sum_equiv (Equiv.inv _)
      intro τ
      have h := Equiv.prod_comp τ
        fun l => cardinalSeparatedFactor lam z l (U (e (τ.symm l)).val)
      simp at h
      convert h using 1
      rfl
    · change ∫ z, densitySeparatedSym S.card
          (fun i l => cardinalSeparatedFactor lam z l _) S *
          cardinalSeparatedAmplitude lam z β β' ∂cardinalSeparatedMeasure d S.card T = _
      simp_rw [cardinal_density_subset_sym_eq]
      exact (integrated_cardinal_symmetric_separated_exact lam hlam hT _ hb β β').symm
    · change ∫ z, densitySeparatedSym S.card
          (fun i l => cardinalSeparatedFactor lam z.2 l _) S *
          cardinalBandAmplitude lam z β β' ∂cardinalBandMeasure d S.card L T = _
      simp_rw [cardinal_density_subset_sym_eq]
      exact ((by
        rw [← integrated_cardinal_matrix_max_one (by omega) lam hL (spatialSubsetConfiguration S U) β β']
        grind [integrated_cardinal_band_separated_exact] : integratedCardinalMatrix lam T (spatialSubsetConfiguration S U) β β' - integratedCardinalMatrix lam L (spatialSubsetConfiguration S U) β β' =
        ∫ z, cardinalSeparatedSymmetricFactor lam z.2 (spatialSubsetConfiguration S U) * cardinalBandAmplitude lam z β β'
          ∂cardinalBandMeasure d S.card L T)).symm
  subst r
  grind

def singletonFirstAction (ad bd D q C)
    (p : Fin n → ℝ) (c)
    (Φ : (HighFrameIndex d D → ℝ) → ℝ) :=
  ∫ᵛ e, highPacketObservable ad bd D 1 D q C c
    (fun _ z eps => ∏ i, localDensityReset ad bd 1 z eps p (fun _ _ => 1) i) Φ e
    ∂<•highPacketSignedMeasure (Measure.dirac ()) ad bd D 1 D q C
      fun _ => finePairUnitMatrix d D

theorem singletonFirstAction_eq_packet {d n : ℕ}
    (ad bd : ℝ) (ha : 0 < ad) (hab : ad < bd) (D q : ℕ) (C : ℝ)
    (p : Fin n → ℝ) (hp : ∀ i, p i ∈ Icc ad bd)
    (c : HighFrameIndex d D → ℝ) (Φ : (HighFrameIndex d D → ℝ) → ℝ) :
    singletonFirstAction ad bd D q C p c Φ =
      highSeparatedPacketAction (Measure.dirac ()) ad bd D 1 D q C
        (fun _ => finePairUnitMatrix d D) c
        (fun _ z eps => ∏ i, localDensityReset ad bd 1 z eps p (fun _ _ => 1) i) Φ := by
  have hb e i :
      |localDensityReset ad bd 1 (densityPacketAtom ad bd D 1 D e).1
        (densityPacketAtom ad bd D 1 D e).2 p (fun _ _ => 1) i| ≤ bd := by
    have he := densityPacketAtom_mem ad bd hab.le D 1 D e
    have hh := localDensityReset_mem_interval ad bd ha hab 1 (by norm_num) _ he.1 _ he.2 p
      (fun _ _ => 1) i (hp i) (by simp)
    grind
  exact highPacketSignedMeasure_factor_integral
    _ ad bd D 1 D q C
    _ (by fun_prop) (integrable_const _)
    c _
    (by fun_prop) _ (pow_nonneg (by linarith) n)
    (fun _ e => finite_density_product_abs_bound _ bd (by linarith) (hb e))
    Φ _ (finePairResponseAtomBound_le q C c Φ)

theorem singletonFirstAction_zero_other_count
    (ad bd) (ha : 0 < ad) (hab : ad < bd) (D q) (hD : 1 ≤ D)
    (hnD : n ≤ D) (hne : n ≠ 1) (C)
    (p : Fin n → ℝ) (hp : ∀ i, p i ∈ Icc ad bd)
    (c) (Φ : (HighFrameIndex d D → ℝ) → ℝ) :
    singletonFirstAction ad bd D q C p c Φ = 0 := by
  rw [singletonFirstAction_eq_packet ad bd ha hab D q C p hp c Φ]
  by_cases hn : n = 0
  · subst n
    unfold highSeparatedPacketAction
    simp_rw [densityPacketAction_mul_right,
      density_packet_product_zero_of_small_count Finset.univ
        ad bd ha hab D 1 D (by norm_num) hD (by simp) (by simp) p _, zero_mul]
    simp
  have hh := highSeparatedPacketAction_count_selector (Measure.dirac ()) ad bd ha hab D 1 D q
    (by norm_num) hD Finset.univ (by simp_all)
    (by simp_all) (by simpa using by omega) p
    (fun _ => fun _ _ => 1) (by fun_prop)
    (by simp) C (fun _ => finePairUnitMatrix d D)
    (by fun_prop) (integrable_const _) c Φ
  simp_all

theorem densitySeparatedSym_one [DecidableEq α] (r)
    (S : Finset α) (hS : S.card = r) : densitySeparatedSym r (fun _ _ => 1) S = 1 := by
  rw [densitySeparatedSym_eq_permutation_average r _ S ((Fintype.equivFin S).trans (finCongr (by simp_all))).symm]
  simp only [Finset.prod_const_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
    Fintype.card_perm, Fintype.card_fin]
  exact div_self (by positivity)

def completeSourceSignedFirstAction (ad bd lam ℓ N μ D M q C U) (p : Fin n → ℝ)
    (c) (Φ : (HighFrameIndex d D → ℝ) → ℝ) :=
  finePairThreeRowFirstAction ad bd ℓ N D M q C U p c Φ +
    singletonFirstAction ad bd D q C p c Φ +
    ∑ i : HigherBandFamilyIndex d D M q ad bd C lam ℓ N μ,
      higherBandFirstAction ad bd lam ℓ (higherBandFamilyUpper d ℓ N μ i.val)
        (higherBandFamilyTarget i.val) (higherBandFamilyGuardDegree M i.val) D q C i.val.2 U p c Φ

/-- The raw complete-source numerator subtracts the global variance
derivative once, after adding every genuine row first action. -/
def completeSourceRawNumerator (ad bd lam ℓ N μ D M q C a V η U) (p g w : Fin n → ℝ)
    (c : HighFrameIndex d D → ℝ) (y) :=
  completeSourceSignedFirstAction ad bd lam ℓ N μ D M q C U p c
    (fun v => highResponseProduct a V η g w (fun i => highFrameFeature (U i)) v y) -
    η^2 * (∏ i, p i) * ∑ i, w i^2 *
      highResponseVarianceTerm a V η g w (fun i => highFrameFeature (U i)) c y i

theorem centered_cardinal_measure_below_one_eq_zero (i : Fin n) (d)
     (hT : 0 < T) (hT1 : T < 1) : centeredCardinalMeasure i d T = 0 := by
  simp [centeredCardinalMeasure, spatialScaleMeasure, spatial_scale_domain_empty_below_one i hT hT1]

theorem higherBand_coarse_below_one_signed_zero (d r m D q a b C lam L T)
    (hT : 0 < T) (hT1 : T < 1) : higherBandSignedRow d r m D q a b C lam L T false = 0 := by
  rw [higherBandSignedRow, higherBandCarrierMeasure,
    (by
      unfold cardinalSeparatedMeasure
      simp_rw [centered_cardinal_measure_below_one_eq_zero _ d hT hT1, Measure.map_zero]
      simp : cardinalSeparatedMeasure d r T = 0), highPacketSignedMeasure, Measure.zero_prod]
  ext1 s hs
  rw [withDensityᵥ_apply (by simp) hs]
  simp

def higherBandFamilyRowIntegral (d D M q a b C lam ell N mu)
    (F : (i : Fin _ × Bool) →
      HigherBandRowMark d (higherBandFamilyTarget i) (higherBandFamilyGuardDegree M i) D q i.2 → ℝ)
    (i : Fin (D-2) × Bool) :=
  ∫ᵛ e, F i e ∂<•higherBandSignedRow d _ _ D q
    a b C lam ell (higherBandFamilyUpper d ell N mu i) i.2

def higherBandPhysicalIntegral (d D M q a b C lam ell N mu F i) :=
  if i.2 = true then
    if ell < higherBandTargetScale d (higherBandFamilyTarget i) N mu then
      higherBandFamilyRowIntegral d D M q a b C lam ell N mu F i else 0
  else higherBandFamilyRowIntegral d D M q a b C lam ell N mu F i

theorem higherBandPhysicalIntegral_selected (d D M q a b C lam ell N mu F i) (hi : HigherBandFamilySelected d D M q a b C lam ell N mu i) :
    higherBandPhysicalIntegral d D M q a b C lam ell N mu F i =
      higherBandFamilyRowIntegral d D M q a b C lam ell N mu F i := by
  unfold higherBandPhysicalIntegral
  by_cases hf : i.2 = true
  · rw [ite_eq_left hf, ite_eq_left (hi.2.1 hf)]
  grind

theorem higherBandPhysicalIntegral_unselected_zero (d D M q a b C lam ell N mu)
    (hell : 1 ≤ ell)
    (hnu : ∀ j : Fin (D-2), 0 < higherBandTargetScale d (j.val+3) N mu)
    (hFine : ∀ j : Fin (D-2), ell < higherBandTargetScale d (j.val+3) N mu → j.val+3 ≤ M)
    (F i) (hi : ¬HigherBandFamilySelected d D M q a b C lam ell N mu i) :
    higherBandPhysicalIntegral d D M q a b C lam ell N mu F i = 0 := by
  rcases i with ⟨j, fine⟩
  cases fine
  · simp [higherBandPhysicalIntegral]
    have hT : 0 < min ell (higherBandTargetScale d (j.val+3) N mu) :=
      by grind
    by_cases hT1 : 1 ≤ min ell (higherBandTargetScale d (j.val+3) N mu)
    · have hzero : higherBandSignedRow d (higherBandFamilyTarget (j,false))
          (higherBandFamilyGuardDegree M (j,false)) D q a b C lam ell
          (higherBandFamilyUpper d ell N mu (j,false)) false = 0 := higherBand_zero_mass_signed_zero d _ D D q a b C lam ell _ hT1 false (by
        apply le_antisymm _ (higherBandRowMass_nonneg d (j.val+3) D D q a b C lam ell
          (min ell (higherBandTargetScale d (j.val+3) N mu)) false)
        apply le_of_not_gt
        intro hp
        apply hi
        change 1 ≤ min ell (higherBandTargetScale d (j.val+3) N mu) ∧
          (false = true → ell < higherBandTargetScale d (j.val+3) N mu) ∧
          j.val+3 ≤ D ∧ 0 < higherBandRowMass d (j.val+3) D D q a b C lam ell
            (min ell (higherBandTargetScale d (j.val+3) N mu)) false
        grind)
      unfold higherBandFamilyRowIntegral
      simp_all
    · have hzero : higherBandSignedRow d (higherBandFamilyTarget (j,false))
          (higherBandFamilyGuardDegree M (j,false)) D q a b C lam ell
          (higherBandFamilyUpper d ell N mu (j,false)) false = 0 := higherBand_coarse_below_one_signed_zero d _ D D q a b C lam ell _ hT (not_le.mp hT1)
      unfold higherBandFamilyRowIntegral
      simp_all
  · simp only [higherBandPhysicalIntegral, ite_true, higherBandFamilyTarget]
    by_cases hactive : ell < higherBandTargetScale d (j.val+3) N mu
    · have hT1 : 1 ≤ higherBandTargetScale d _ N mu := hell.trans hactive.le
      have hzero : higherBandSignedRow d (higherBandFamilyTarget (j,true))
          (higherBandFamilyGuardDegree M (j,true)) D q a b C lam ell
          (higherBandFamilyUpper d ell N mu (j,true)) true = 0 := higherBand_zero_mass_signed_zero d _ M D q a b C lam ell _ hT1 true (by
        apply le_antisymm _ (higherBandRowMass_nonneg d (j.val+3) M D q a b C lam ell
          (higherBandTargetScale d (j.val+3) N mu) true)
        apply le_of_not_gt
        intro hp
        apply hi
        simpa using ⟨hT1, fun _ => hactive, hFine j hactive, hp⟩)
      unfold higherBandFamilyRowIntegral
      simp_all
    grind

theorem higherBandFamily_signedIntegral_sum_eq_physical (d D M q a b C lam ell N mu)
    (hell : 1 ≤ ell)
    (hnu : ∀ j : Fin (D-2), 0 < higherBandTargetScale d (j.val+3) N mu)
    (hFine : ∀ j : Fin (D-2), ell < higherBandTargetScale d (j.val+3) N mu → j.val+3 ≤ M)
    (F) :
    ∑ i : HigherBandFamilyIndex d D M q a b C lam ell N mu,
      higherBandFamilyRowIntegral d D M q a b C lam ell N mu F i.val =
      ∑ i : Fin _ × Bool, higherBandPhysicalIntegral d D M q a b C lam ell N mu F i := by
  classical
  exact (Finset.sum_congr_set {i | HigherBandFamilySelected d D M q a b C lam ell N mu i}
    _
    _
    (by grind [higherBandPhysicalIntegral_selected])
    (by grind [higherBandPhysicalIntegral_unselected_zero])).symm

def higherBandPhysicalFirstAction (ad bd lam ell N mu D M q C U) (p : Fin n → ℝ)
    (c) (Φ : (HighFrameIndex d D → ℝ) → ℝ)
    (i : Fin (D-2) × Bool) :=
  if i.2 = true then
    if ell < higherBandTargetScale d (higherBandFamilyTarget i) N mu then
      higherBandFirstAction ad bd lam ell (higherBandFamilyUpper d ell N mu i)
        (higherBandFamilyTarget i) (higherBandFamilyGuardDegree M i) D q C i.2 U p c Φ else 0
  else higherBandFirstAction ad bd lam ell (higherBandFamilyUpper d ell N mu i)
    (higherBandFamilyTarget i) (higherBandFamilyGuardDegree M i) D q C i.2 U p c Φ

theorem higherBandFamilyFirstAction_eq_physical (ad bd lam ell N mu D M q C) (hell : 1 ≤ ell)
    (hnu : ∀ j : Fin (D-2), 0 < higherBandTargetScale d (j.val+3) N mu)
    (hFine : ∀ j : Fin (D-2), ell < higherBandTargetScale d (j.val+3) N mu → j.val+3 ≤ M)
    (U) (p : Fin n → ℝ)
    (c) (Φ : (HighFrameIndex d D → ℝ) → ℝ) :
    ∑ i : HigherBandFamilyIndex d D M q ad bd C lam ell N mu,
      higherBandFirstAction ad bd lam ell (higherBandFamilyUpper d ell N mu i.val)
        (higherBandFamilyTarget i.val) (higherBandFamilyGuardDegree M i.val) D q C i.val.2 U p c Φ =
      ∑ i : Fin _ × Bool, higherBandPhysicalFirstAction ad bd lam ell N mu D M q C U p c Φ i := higherBandFamily_signedIntegral_sum_eq_physical d D M q ad bd C lam ell N mu hell hnu hFine fun (i : Fin (D-2) × Bool)
      e =>
    highPacketObservable ad bd (higherBandFamilyGuardDegree M i) _ D q C c
      (fun ζ z eps => ∏ j, localDensityReset ad bd _ z eps p
        (fun j l => higherBandCarrierFactor d (higherBandFamilyTarget i) lam i.2 ζ l (U j)) j) Φ e

theorem integrated_cardinal_matrix_fin_cast (h : m = n) (lam T U) (β β' : HighFrameIndex d D) :
    integratedCardinalMatrix lam T (U ∘ finCongr h) β β' = integratedCardinalMatrix lam T U β β' := by
  subst n
  rfl

theorem higherBandActualMatrix_full_subset (lam L T fine)
    (U : Fin n → Covariate d) :
    (higherBandActualMatrix lam L T fine (spatialSubsetConfiguration Finset.univ U) : HighFrameIndex d D → _ → ℝ) =
      higherBandActualMatrix lam L T fine U := by
  funext β β'
  have integrated_cardinal_matrix_full_subset (T) : integratedCardinalMatrix lam T (spatialSubsetConfiguration Finset.univ U) β β' =
    integratedCardinalMatrix lam T U β β' := by
    let S : Finset (Fin n) := Finset.univ
    let h : S.card = n := by simp [S]
    let τ := ((finCongr h).symm.trans ((finCongr (by simp)).trans (Fintype.equivFin S).symm)).trans ⟨Subtype.val, fun j => ⟨j, Finset.mem_univ j⟩,
      by tauto, by tauto⟩
    have hc : spatialSubsetConfiguration S U = (U ∘ τ) ∘ finCongr h := by
      rfl
    rw [hc, integrated_cardinal_matrix_fin_cast h]
    exact integrated_cardinal_matrix_perm τ lam T U β β'
  cases fine <;> simp [higherBandActualMatrix, globalCardinalBandMatrix, integrated_cardinal_matrix_full_subset]

def higherBandFamilyFirstAction (ad bd lam ℓ N μ D M q C U) (p : Fin n → ℝ)
    (c) (Φ : (HighFrameIndex d D → ℝ) → ℝ) :=
  ∑ i : HigherBandFamilyIndex d D M q ad bd C lam ℓ N μ,
    higherBandFirstAction ad bd lam ℓ (higherBandFamilyUpper d ℓ N μ i.val)
      (higherBandFamilyTarget i.val) (higherBandFamilyGuardDegree M i.val) D q C i.val.2 U p c Φ

theorem higherBandFamilyFirstAction_zero_small_count
    (ad bd lam ℓ N μ) (ha : 0 < ad) (hab : ad < bd)
    (D M q) (hD : 1 ≤ D) (hnD : n ≤ D) (hn : n ≤ 2) (C U) (hU : ∀ i j, |U i j| ≤ 2)
    (p : Fin n → ℝ) (hp : ∀ i, p i ∈ Icc ad bd)
    (c) (Φ : (HighFrameIndex d D → ℝ) → ℝ) :
    higherBandFamilyFirstAction ad bd lam ℓ N μ D M q C U p c Φ = 0 := by
  apply Finset.sum_eq_zero
  intro i _
  have hr := (higherBandFamily_target_bounds d D M q ad bd C lam ℓ N μ i).1
  exact higherBandFirstAction_zero_small_count ad bd lam ℓ _ ha hab i.property.1
    _ _ D q (by omega) hD hnD (by omega) C i.val.2 U hU p hp c Φ

theorem completeSourceSignedFirstAction_eq_family
    (ad bd lam ℓ N μ D M q C U) (p : Fin n → ℝ)
    (c) (Φ : (HighFrameIndex d D → ℝ) → ℝ) :
    completeSourceSignedFirstAction ad bd lam ℓ N μ D M q C U p c Φ =
      finePairThreeRowFirstAction ad bd ℓ N D M q C U p c Φ +
        singletonFirstAction ad bd D q C p c Φ +
        higherBandFamilyFirstAction ad bd lam ℓ N μ D M q C U p c Φ := rfl

theorem completeSourceRawNumerator_count_zero [NeZero d]
    (ad bd lam ℓ N μ) (ha : 0 < ad) (hab : ad < bd)
    (D M q) (hD : 1 ≤ D) (C a V η U p g w)
    (c : HighFrameIndex d D → ℝ) (y : Fin 0 → Fin 3) :
    completeSourceRawNumerator ad bd lam ℓ N μ D M q C a V η U p g w c y = 0 := by
  unfold completeSourceRawNumerator
  rw [completeSourceSignedFirstAction_eq_family,
    finePairThreeRowFirstAction_small_count (by omega) ad bd ℓ N ha hab D M q hD C U p
      (by simp) c,
    singletonFirstAction_zero_other_count ad bd ha hab D q hD (by omega) (by omega)
      C p (by simp) c,
    higherBandFamilyFirstAction_zero_small_count ad bd lam ℓ N μ ha hab D M q hD
      (by omega) (by omega) C U (by simp) p (by simp) c]
  simp

theorem completeSourceRawNumerator_count_one [NeZero d]
    (ad bd lam ℓ N μ) (ha : 0 < ad) (hab : ad < bd)
    (D M q) (hD : 1 ≤ D) (hq : 1 ≤ q) (C a V η) (hC : C ≠ 0)
    (U) (hU : ∀ i j, |U i j| ≤ 2)
    (p g w) (hp : ∀ i, p i ∈ Icc ad bd)
    (c : HighFrameIndex d D → ℝ) (y : Fin 1 → Fin 3) :
    completeSourceRawNumerator ad bd lam ℓ N μ D M q C a V η U p g w c y = 0 := by
  unfold completeSourceRawNumerator
  rw [completeSourceSignedFirstAction_eq_family,
    finePairThreeRowFirstAction_small_count (by omega) ad bd ℓ N ha hab D M q hD C U p hp c,
    higherBandFamilyFirstAction_zero_small_count ad bd lam ℓ N μ ha hab D M q hD
      hD (by omega) C U hU p hp c,
    (by
      rw [(by
        rw [singletonFirstAction_eq_packet ad bd ha hab D q C p hp c (fun v => highResponseProduct a V η g w (fun i => highFrameFeature (U i)) v y)]
        unfold highSeparatedPacketAction
        simp_rw [densityPacketAction_mul_right]
        have hh := density_packet_product_count_selector Finset.univ
          ad bd ha hab D 1 D (by norm_num) hD (by simp_all)
          (by simp_all) p fun _ _ => 1
        have hpow : (Finset.univ : Finset (Fin 1)).powersetCard 1 = {Finset.univ} := by
          rfl
        simp only [Finset.card_univ, Fintype.card_fin, ite_true, hpow, Finset.sum_singleton,
          densitySeparatedSym_one 1 Finset.univ _, mul_one] at hh
        simp_all : singletonFirstAction ad bd D q C p c (fun v => highResponseProduct a V η g w (fun i => highFrameFeature (U i)) v y) =
        (∏ i, p i) * responseMatrixAction q C (finePairUnitMatrix d D) c (fun v => highResponseProduct a V η g w (fun i => highFrameFeature (U i)) v y))]
      have he := high_response_matrix_heat q hq C a V η _ hC
        (finePairUnitMatrix_symmetric d D) g w (fun i => highFrameFeature (U i)) c y
        (fun _ => 1) (by
          intro i l
          have hil : i = l := Subsingleton.elim _ _
          simp [finePairUnitMatrix_kernel, hil])
      grind : singletonFirstAction ad bd D q C p c
      (fun v => highResponseProduct a V η g w (fun i => highFrameFeature (U i)) v y) =
      η^2 * (∏ i, p i) * ∑ i, w i^2 *
        highResponseVarianceTerm a V η g w (fun i => highFrameFeature (U i)) c y i)]
  ring

end

theorem half_minus_rateExponent (hs : 1 < s) (hd : 4 * s < d) :
    1 / 2 - rateExponent s d = (d - 4 * s) / (2 * (d + 4)) := by
  grind [rateExponent]

theorem stretchConstant_pos (hs : 1 < s) (hd : 4 * s < d)
    (hτ : 0 < τ) : 0 < stretchConstant s d τ := by
  unfold stretchConstant
  have : 0 < d + 4 := by linarith
  positivity

/-- The upper allocation's leading square-root coefficient `a_*`. -/
def upperSaddleCoefficient (s d τ) :=
  Real.sqrt (8 * τ * (d - 4 * s) / ((d + 4) * (s - 1)))

/-- The lower allocation's leading coefficient `m_*`. -/
def lowerSaddleCoefficient (s d τ) :=
  Real.sqrt (8 * (d - 4 * s) * (s - 1) / (d ^ 2 * (d + 4) * τ))

/-- The upper saddle identifies the paper's stretched-exponential constant. -/
theorem upper_saddle_stretchConstant (hs : 1 < s)
    (hd : 4 * s < d) (hτ : 0 < τ) :
    2 * (s - 1) / (d + 4) * upperSaddleCoefficient s d τ = stretchConstant s d τ := by
  have hd₀ : 0 < d := by linarith
  have hu : 0 ≤ 8 * τ * (d - 4 * s) / ((d + 4) * (s - 1)) := by positivity
  have hk : 0 ≤ 2 * τ * (s - 1) * (d - 4 * s) / (d + 4) ^ 3 := by positivity
  unfold upperSaddleCoefficient stretchConstant
  apply (sq_eq_sq₀ (by positivity) (by positivity)).1
  simp [mul_pow, div_pow, Real.sq_sqrt hu, Real.sq_sqrt hk]
  grind

/-- Logarithm of the unrounded bandwidth `h°` in `eq:Urate-h`. -/
def spatialBalanceLog (s d L T : ℝ) :=
  2 / (d + 4) * (-L + 2 * ((s - 1) / d) * (L + T))

/-- Exact equality of the bias and pair-noise logarithms, before rounding. -/
theorem spatial_balance (hs : 1 < s) (hd : 4 * s < d) (L T) :
    2 * spatialBalanceLog s d L T - 2 * ((s - 1) / d) * (L + T) =
      -L - d / 2 * spatialBalanceLog s d L T := by
  grind [spatialBalanceLog]

/-- The exact risk exponent identity in `eq:Urate-scale`. -/
theorem spatial_balance_rate (hs : 1 < s) (hd : 4 * s < d) (L T) :
    -L - d / 2 * spatialBalanceLog s d L T =
      -rateExponent s d * L - 2 * (s - 1) / (d + 4) * T := by
  grind [spatialBalanceLog, rateExponent]

/-- Exact algebra of the lower saddle's logarithm of `N`. -/
def lowerSaddleLogN (s d L ω τ M : ℝ) :=
  ((d - 4 * s) / d * L - (1 + 4 * s / d) * ω - 2 * τ * M) / (d + 4)

/-- Logarithm of the general rate scale, with arbitrary log-power `a`. -/
def rateLog (lam κ a x) :=
  -lam * Real.log x - κ * Real.sqrt (Real.log x) + a * Real.log (Real.log x)

/-- A total real-valued definition of the scale; asymptotic results use `x > 1`. -/
def rateScale (lam κ a x) := Real.exp (rateLog lam κ a x)

theorem rateScale_pos (lam κ a x) : 0 < rateScale lam κ a x := Real.exp_pos _

theorem rateScale_eq_base_mul_correction (lam κ a x) :
    rateScale lam κ a x = Real.exp (-lam * Real.log x) *
      Real.exp (-κ * Real.sqrt (Real.log x) + a * Real.log (Real.log x)) := by
  unfold rateScale rateLog
  rw [← Real.exp_add]
  ring

/-- Equivalence with the paper's product using real powers. -/
theorem rateScale_eq_rpow (lam κ a) {x } (hx : 1 < x) :
    rateScale lam κ a x =
      x ^ (-lam) * Real.exp (-κ * Real.sqrt (Real.log x)) * Real.log x ^ a := by
  rw [Real.rpow_def_of_pos (by linarith), Real.rpow_def_of_pos (Real.log_pos hx)]
  unfold rateScale rateLog
  rw [← Real.exp_add, ← Real.exp_add]
  ring

theorem tendsto_sqrt_log_div_log :
    Tendsto (fun x => Real.sqrt (Real.log x) / Real.log x) atTop (𝓝 0) :=
  (by
    refine (tendsto_rpow_neg_atTop (by norm_num : 0 < (1 / 2 : ℝ))).congr' ?_
    filter_upwards [eventually_gt_atTop _] with x hx
    rw [Real.sqrt_eq_rpow, ← Real.rpow_sub_one hx.ne']
    norm_num : Tendsto (fun x => Real.sqrt x / x) atTop (𝓝 0)).comp Real.tendsto_log_atTop

theorem tendsto_const_div_log (c) :
    Tendsto (fun x => c / Real.log x) atTop (𝓝 0) := by
  simpa [div_eq_mul_inv] using Real.tendsto_log_atTop.inv_tendsto_atTop.const_mul c

/-- Every fixed square-root and iterated-log correction is subpolynomial. -/
theorem tendsto_correction_div_log (κ a) :
    Tendsto (fun x =>
      (-κ * Real.sqrt (Real.log x) + a * Real.log (Real.log x)) / Real.log x)
      atTop (𝓝 0) := by
  have h := (tendsto_sqrt_log_div_log.const_mul (-κ)).add
    ((Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp Real.tendsto_log_atTop).const_mul a)
  grind

/-- A stretched exponential in `sqrt(log x)` defeats every fixed log-power. -/
theorem tendsto_stretched_log_factor (hκ : 0 < κ) (a) :
    Tendsto (fun x =>
      Real.exp (-κ * Real.sqrt (Real.log x) + a * Real.log (Real.log x)))
      atTop (𝓝 0) := by
  have hs : Tendsto (fun x => Real.sqrt (Real.log x)) atTop atTop := by
    simpa [Real.sqrt_eq_rpow, Function.comp_def] using
      (tendsto_rpow_atTop (by simp)).comp Real.tendsto_log_atTop
  have hr : Tendsto (fun x => -κ + a *
      (Real.log (Real.log x) / Real.sqrt (Real.log x))) atTop (𝓝 (-κ)) := by
    simpa using tendsto_const_nhds.add (((by
      simpa [Real.sqrt_eq_rpow] using
        (isLittleO_log_rpow_atTop (by simp)).tendsto_div_nhds_zero : Tendsto (fun x => Real.log x / Real.sqrt x) atTop (𝓝 0)).comp Real.tendsto_log_atTop).const_mul a)
  apply Real.tendsto_exp_atBot.comp
  refine (hs.atTop_mul_neg (neg_neg_of_pos hκ) hr).congr' ?_
  filter_upwards [eventually_gt_atTop _] with x hx
  have hp := (Real.sqrt_pos.2 (Real.log_pos hx)).ne'
  field_simp

/-- A quantitative eventual form of subpolynomiality, on both sides. -/
theorem eventually_correction_between_powers (κ a) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x : ℝ in atTop,
      x ^ (-ε) ≤ Real.exp (-κ * Real.sqrt (Real.log x) + a * Real.log (Real.log x)) ∧
      Real.exp (-κ * Real.sqrt (Real.log x) + a * Real.log (Real.log x)) ≤ x ^ ε := by
  have h := tendsto_correction_div_log κ a
  filter_upwards [h.eventually (lt_mem_nhds (neg_lt_zero.2 hε)),
    h.eventually (gt_mem_nhds hε), eventually_gt_atTop _] with x hlo hhi hx
  have hl := Real.log_pos hx
  have hx₀ : 0 < x := by linarith
  rw [Real.rpow_def_of_pos hx₀, Real.rpow_def_of_pos hx₀]
  constructor
  · apply Real.exp_le_exp.2
    have := (lt_div_iff₀ hl).1 hlo
    linarith
  · apply Real.exp_le_exp.2
    have := (div_lt_iff₀ hl).1 hhi
    linarith

theorem tendsto_normalized_log_scale (lam κ a c) :
    Tendsto (fun x => (-c - rateLog lam κ a x) / Real.log x) atTop (𝓝 lam) := by
  have h := tendsto_const_nhds (x := lam).sub
    (tendsto_correction_div_log κ a) |>.sub (tendsto_const_div_log c)
  simp only [sub_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 1] with x hx
  have hl := (Real.log_pos hx).ne'
  unfold rateLog
  grind

/-- The paper indexes risk by integer sample size. The bracket remains a hypothesis. -/
def HasNatRateBracket (risk : ℕ → ℝ) (lam κ a Γ) :=
  ∃ c C, 0 < c ∧ 0 < C ∧
    ∀ᶠ n : ℕ in atTop, c * rateScale lam κ a n ≤ risk n ∧
      risk n ≤ C * rateScale lam κ (a + Γ) n

theorem log_rateScale (lam κ a x) :
    Real.log (rateScale lam κ a x) = rateLog lam κ a x := Real.log_exp _

/-- Conditional natural-sample-size version of the exponent limit. -/
theorem exponent_limit_nat_of_rateBracket
    (h : HasNatRateBracket risk lam κ a Γ) :
    Tendsto (fun n => -Real.log (risk n) / Real.log n) atTop (𝓝 lam) := by
  obtain ⟨c, C, hc, hC, hb⟩ := h
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    ((tendsto_normalized_log_scale lam κ _ _).comp tendsto_natCast_atTop_atTop)
    ((tendsto_normalized_log_scale lam κ a _).comp tendsto_natCast_atTop_atTop)
  have log_rateScale (a x) : Real.log (rateScale lam κ a x) = rateLog lam κ a x := Real.log_exp _
  · filter_upwards [hb, tendsto_natCast_atTop_atTop.eventually
      (eventually_gt_atTop (1 : ℝ))] with n hn hn₁
    have hr := (mul_pos hc (rateScale_pos _ _ _ _)).trans_le hn.1
    have hl := Real.log_le_log hr hn.2
    rw [Real.log_mul hC.ne' (by grind), log_rateScale] at hl
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  · filter_upwards [hb, tendsto_natCast_atTop_atTop.eventually
      (eventually_gt_atTop (1 : ℝ))] with n hn hn₁
    have hl := Real.log_le_log (mul_pos hc (rateScale_pos _ _ _ _)) hn.1
    rw [Real.log_mul hc.ne' (rateScale_pos _ _ _ _).ne', log_rateScale] at hl
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)

/-- The width `S=a_* sqrt(log n)-C_S`. -/
def allocationWidth (a C x) := a * Real.sqrt (Real.log x) - C

/-- The candidate terminal depth `T°`, before dyadic flooring. -/
def candidateTerminalDepth (a C H γ x) :=
  allocationWidth a C x - Real.log (H * allocationWidth a C x) - γ * Real.log (allocationWidth a C x)

theorem tendsto_sqrt_log_atTop :
    Tendsto (fun x => Real.sqrt (Real.log x)) atTop atTop := by
  simpa [Real.sqrt_eq_rpow, Function.comp_def] using
    (tendsto_rpow_atTop (by simp)).comp Real.tendsto_log_atTop

theorem allocationWidth_tendsto_atTop (ha : 0 < a) (C) :
    Tendsto (allocationWidth a C) atTop atTop := by
  have h := tendsto_atTop_add_const_right atTop (-C)
    (tendsto_sqrt_log_atTop.const_mul_atTop ha)
  tauto

theorem allocationWidth_div_sqrt_log_limit (a C) :
    Tendsto (fun x => allocationWidth a C x / Real.sqrt (Real.log x)) atTop (𝓝 a) := by
  have h := tendsto_const_nhds (x := a).sub (by
    simpa [div_eq_mul_inv] using tendsto_sqrt_log_atTop.inv_tendsto_atTop.const_mul C)
  simp at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop _] with x hx
  have hp := (Real.sqrt_pos.2 (Real.log_pos hx)).ne'
  unfold allocationWidth
  field_simp

/-- Natural flooring of the terminal log-cell count. -/
def roundedTerminalDepth (δ L T : ℝ) :=
  δ * Nat.floor ((L + T) / δ) - L

/-- The exact one-cell loss due to dyadic terminal-depth rounding. -/
theorem roundedTerminalDepth_bounds (hδ : 0 < δ) (hLT : 0 ≤ L + T) :
    T - δ < roundedTerminalDepth δ L T ∧ roundedTerminalDepth δ L T ≤ T := by
  have hum := mul_le_mul_of_nonneg_left (Nat.floor_le (div_nonneg hLT hδ.le)) hδ.le
  have hlm := mul_lt_mul_of_pos_left (Nat.lt_floor_add_one ((L + T) / δ)) hδ
  have he : δ * ((L + T) / δ) = L + T := by field_simp
  grind [roundedTerminalDepth]

/-- Dyadic flooring changes the scalar risk scale by a bounded fixed factor. -/
theorem rounded_saddle_scale_bounds
    (hδ : 0 < δ) (hLT : 0 ≤ L + T) (hc : 0 ≤ c) :
    Real.exp (-lam * L - c * T) ≤ Real.exp (-lam * L - c * roundedTerminalDepth δ L T) ∧
      Real.exp (-lam * L - c * roundedTerminalDepth δ L T) ≤
        Real.exp (c * δ) * Real.exp (-lam * L - c * T) := by
  obtain ⟨hl, hu⟩ := roundedTerminalDepth_bounds hδ hLT
  constructor
  · gcongr
  · rw [← Real.exp_add]
    apply Real.exp_le_exp.2
    nlinarith

/-- The candidate terminal-cell count is eventually nonnegative. -/
theorem eventually_terminal_cell_log_nonneg
    (ha : 0 < a) (hH : 0 < H) (C γ) :
    ∀ᶠ x : ℝ in atTop, 0 ≤ Real.log x + candidateTerminalDepth a C H γ x := by
  filter_upwards [Real.tendsto_log_atTop.eventually (eventually_ge_atTop 0),
    ((by
      have hw := allocationWidth_tendsto_atTop ha C
      refine (hw.atTop_mul_pos zero_lt_one ((by
        have hw := allocationWidth_tendsto_atTop ha C
        have hc : Tendsto (fun x => Real.log H / allocationWidth a C x) atTop (𝓝 0) := by
          simpa [div_eq_mul_inv] using hw.inv_tendsto_atTop.const_mul _
        have ht := (tendsto_const_nhds (x := (1 : ℝ)).sub ((Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hw).const_mul (1 + γ))).sub hc
        simp only [mul_zero, sub_zero] at ht
        refine ht.congr' ?_
        filter_upwards [hw.eventually (eventually_gt_atTop 0)] with x hx
        unfold candidateTerminalDepth
        rw [Real.log_mul hH.ne' hx.ne']
        grind : Tendsto (fun x => candidateTerminalDepth a C H γ x / allocationWidth a C x)
        atTop (𝓝 1)))).congr' ?_
      filter_upwards [hw.eventually (eventually_gt_atTop 0)] with x hx
      grind : Tendsto (candidateTerminalDepth a C H γ) atTop atTop)).eventually (eventually_ge_atTop 0)]
    with x hx ht
  positivity

/-- This is the full scalar saddle rate after dyadic terminal-depth rounding. -/
theorem rounded_upper_saddle_scale_bracket
    (ha : 0 < a) (hH : 0 < H) (hδ : 0 < δ) (C γ lam) (hc : 0 ≤ c) :
    ∃ A B, 0 < A ∧ 0 < B ∧ ∀ᶠ x : ℝ in atTop,
      A * Real.exp (-lam * Real.log x - c * a * Real.sqrt (Real.log x) +
        c * (1 + γ) / 2 * Real.log (Real.log x)) ≤
          Real.exp (-lam * Real.log x - c * roundedTerminalDepth δ (Real.log x) (candidateTerminalDepth a C H γ x)) ∧
      Real.exp (-lam * Real.log x - c * roundedTerminalDepth δ (Real.log x) (candidateTerminalDepth a C H γ x)) ≤
        B * Real.exp (-lam * Real.log x - c * a * Real.sqrt (Real.log x) +
          c * (1 + γ) / 2 * Real.log (Real.log x)) := by
  obtain ⟨A, B, hA, hB, hb⟩ := (by
    let Q := Real.exp (c * (C + Real.log H + (1 + γ) * Real.log a))
    have hQ : 0 < Q := Real.exp_pos _
    have ht : Tendsto (fun x =>
      Real.exp (-lam * Real.log x - c * candidateTerminalDepth a C H γ x) /
        Real.exp (-lam * Real.log x - c * a * Real.sqrt (Real.log x) +
          c * (1 + γ) / 2 * Real.log (Real.log x))) atTop
      (𝓝 (Real.exp (c * (C + Real.log H + (1 + γ) * Real.log a)))) := by
      have hl := Real.continuous_exp.continuousAt.tendsto.comp (((by
        have hl : Tendsto (fun x => Real.log (allocationWidth a C x) - Real.log (Real.log x) / 2)
          atTop (𝓝 (Real.log a)) := by
          refine ((Real.continuousAt_log ha.ne').tendsto.comp (allocationWidth_div_sqrt_log_limit a C)).congr' ?_
          filter_upwards [eventually_gt_atTop _,
            (allocationWidth_tendsto_atTop ha C).eventually (eventually_gt_atTop _)] with x hx hw
          simp
          rw [Real.log_div hw.ne' (Real.sqrt_pos.2 (Real.log_pos hx)).ne', Real.log_sqrt (Real.log_pos hx).le]
        refine (tendsto_const_nhds (x := -C - Real.log H).sub (hl.const_mul (1 + γ))).congr' ?_
        filter_upwards [(allocationWidth_tendsto_atTop ha C).eventually
          (eventually_gt_atTop _)] with x hw
        unfold candidateTerminalDepth allocationWidth
        unfold allocationWidth at hw
        rw [Real.log_mul hH.ne' hw.ne']
        ring : Tendsto (fun x => candidateTerminalDepth a C H γ x - a * Real.sqrt (Real.log x) +
        (1 + γ) / 2 * Real.log (Real.log x)) atTop
          (𝓝 (-C - Real.log H - (1 + γ) * Real.log a)))).const_mul (-c))
      have hvalue : -c * (-C - Real.log H - (1 + γ) * Real.log a) =
          c * (C + Real.log H + (1 + γ) * Real.log a) := by ring
      rw [hvalue] at hl
      apply hl.congr'
      filter_upwards [] with x
      simp only [Function.comp_apply]
      rw [← Real.exp_sub]
      ring
    use Q / 2, 2 * Q, by positivity, by positivity
    filter_upwards [ht.eventually (lt_mem_nhds (by linarith : Q / 2 < Q)),
      ht.eventually (gt_mem_nhds (by linarith : Q < 2 * Q))] with x hlo hhi
    have hp := Real.exp_pos (-lam * Real.log x - c * a * Real.sqrt (Real.log x) +
      c * (1 + γ) / 2 * Real.log (Real.log x))
    exact ⟨((lt_div_iff₀ hp).1 hlo).le, ((div_lt_iff₀ hp).1 hhi).le⟩ : ∃ A B, 0 < A ∧ 0 < B ∧ ∀ᶠ x : ℝ in atTop,
    A * Real.exp (-lam * Real.log x - c * a * Real.sqrt (Real.log x) +
      c * (1 + γ) / 2 * Real.log (Real.log x)) ≤
        Real.exp (-lam * Real.log x - c * candidateTerminalDepth a C H γ x) ∧
    Real.exp (-lam * Real.log x - c * candidateTerminalDepth a C H γ x) ≤
      B * Real.exp (-lam * Real.log x - c * a * Real.sqrt (Real.log x) +
        c * (1 + γ) / 2 * Real.log (Real.log x)))
  use A, Real.exp (c * δ) * B, hA, by positivity
  filter_upwards [hb, eventually_terminal_cell_log_nonneg ha hH C γ] with x hx ht
  obtain ⟨hl, hu⟩ := rounded_saddle_scale_bounds hδ ht hc
  constructor
  · linarith
  · have hm := mul_le_mul_of_nonneg_left hx.2 (Real.exp_pos (c * δ)).le
    linarith

/-- The lower profile-degree threshold is met eventually by the actual width. -/
theorem eventually_width_degree_threshold (ha : 0 < a) (hβ : 0 < β)
    (C) (q : ℕ) :
    ∀ᶠ x : ℝ in atTop, q + 2 ≤ β * allocationWidth a C x / 4 := by
  have he := ((allocationWidth_tendsto_atTop ha C).const_mul_atTop
    (by positivity : 0 < β / 4)).eventually (eventually_ge_atTop ((q : ℝ) + 2))
  grind

/-- Every fixed power of the logarithm is negligible relative to the sample size. -/
theorem tendsto_log_power_div_sample (p : ℝ) :
    Tendsto (fun x => Real.log x ^ p / x) atTop (𝓝 0) := by
  simpa using (isLittleO_log_rpow_rpow_atTop p (by norm_num : (0 : ℝ) < 1)).tendsto_div_nhds_zero

/-- A concrete eventual version sufficient for sample-size guards on degree scales. -/
theorem eventually_log_power_lt_sample (p A : ℝ) (hδ : 0 < δ) :
    ∀ᶠ x : ℝ in atTop, A * Real.log x ^ p < δ * x := by
  have h := (tendsto_log_power_div_sample p).const_mul A
  simp at h
  filter_upwards [h.eventually (gt_mem_nhds hδ), eventually_gt_atTop _] with x hx hx₀
  exact (div_lt_iff₀ hx₀).1 (by grind)

def densityIntervalExponent (a b) :=
  Real.log ((Real.sqrt b + Real.sqrt a) / (Real.sqrt b - Real.sqrt a))

def shrunkDensityExponent (a b) (M : ℕ) :=
  densityIntervalExponent (a + (M : ℝ)⁻¹) (b - (M : ℝ)⁻¹)

theorem densityIntervalExponent_pos (ha : 0 < a) (hab : a < b) :
    0 < densityIntervalExponent a b := by
  have hsa := Real.sqrt_pos.2 ha
  apply Real.log_pos
  exact (one_lt_div (sub_pos.2 (Real.sqrt_lt_sqrt ha.le hab))).2 (by linarith)

theorem densityIntervalExponent_shrink_mono
    (ha : 0 < a) (ht : 0 ≤ t) (hab : a + t < b - t) :
    densityIntervalExponent a b ≤ densityIntervalExponent (a + t) (b - t) := by
  have hab0 : a < b := by linarith
  have hA := Real.sqrt_nonneg a
  have hB := Real.sqrt_nonneg (b - t)
  have hAA : Real.sqrt a ≤ Real.sqrt (a + t) := Real.sqrt_le_sqrt (by linarith)
  have hBB : Real.sqrt (b - t) ≤ Real.sqrt b := Real.sqrt_le_sqrt (by linarith)
  have hden := sub_pos.2 (Real.sqrt_lt_sqrt ha.le hab0)
  apply Real.log_le_log (by positivity)
  apply (div_le_div_iff₀ hden (sub_pos.2 (Real.sqrt_lt_sqrt (by positivity) hab))).2
  nlinarith

/-- The fixed `Cτ` exists before the sample size is chosen. No exponent estimate is assumed. -/
theorem exists_shrunkDensityExponent_control (ha : 0 < a) (hab : a < b) :
    ∃ Cτ, 0 ≤ Cτ ∧ ∀ᶠ M : ℕ in atTop,
      densityIntervalExponent a b ≤ shrunkDensityExponent a b M ∧
      (shrunkDensityExponent a b M - densityIntervalExponent a b) * M ≤ Cτ := by
  have hf : DifferentiableAt ℝ (fun t => densityIntervalExponent (a + t) (b - t)) 0 := by
    have hb : 0 < b := ha.trans hab
    apply DifferentiableAt.log
    · apply DifferentiableAt.div
      · apply DifferentiableAt.add
        · exact ((differentiableAt_const b).sub differentiableAt_id).sqrt (by simpa using hb.ne')
        · exact ((differentiableAt_const a).add differentiableAt_id).sqrt (by simpa using ha.ne')
      · apply DifferentiableAt.sub
        · exact ((differentiableAt_const b).sub differentiableAt_id).sqrt (by simpa using hb.ne')
        · exact ((differentiableAt_const a).add differentiableAt_id).sqrt (by simpa using ha.ne')
      grind
    grind
  obtain ⟨K, hK⟩ := hf.isBigO_sub.bound
  have ht : Tendsto (fun M : ℕ => (M : ℝ)⁻¹) atTop (𝓝 0) := tendsto_natCast_atTop_atTop.inv_tendsto_atTop
  have hsmall := ht.eventually (gt_mem_nhds (by linarith : 0 < (b - a) / 2))
  use max K 0, le_max_right _ _
  filter_upwards [ht.eventually hK, hsmall, eventually_ge_atTop _] with M hbound hMsmall hM
  have hMpos : 0 < (M : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hM)
  have hmono := densityIntervalExponent_shrink_mono ha (inv_nonneg.2 hMpos.le)
    (by linarith : a + (M : ℝ)⁻¹ < b - (M : ℝ)⁻¹)
  change densityIntervalExponent a b ≤ shrunkDensityExponent a b M at hmono
  constructor
  · linarith
  · simp at hbound
    change |shrunkDensityExponent a b M - densityIntervalExponent a b| ≤ K * (M : ℝ)⁻¹ at hbound
    rw [abs_of_nonneg (sub_nonneg.2 hmono)] at hbound
    have hb := mul_le_mul_of_nonneg_right hbound hMpos.le
    rw [mul_assoc, inv_mul_cancel₀ hMpos.ne', mul_one] at hb
    grind

end NearlyMinimax
