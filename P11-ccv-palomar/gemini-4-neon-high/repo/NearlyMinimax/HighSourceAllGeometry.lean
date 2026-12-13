module

public import NearlyMinimax.CompleteSourceRows
public import NearlyMinimax.HighResponseTensorTail
public import NearlyMinimax.FinePairAllCounts
public import NearlyMinimax.HighCardinalScores
public import NearlyMinimax.CardinalGlobalBandL2
public import NearlyMinimax.SpatialSubsetIntegral
public import NearlyMinimax.FinePairUnionMassAnnihilation
public import NearlyMinimax.HigherBandOmissions
public import NearlyMinimax.OrdinaryFineAliasSaddleEnvelope
public import NearlyMinimax.HighSpatialEnvelopes
public import NearlyMinimax.HighUnionFisher

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped BigOperators
namespace NearlyMinimax
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
attribute [local instance] Classical.propDecidable

def completeSourceHigherGeometryEnvelope {d n D : ℕ} (aD bD c0 ℓ N μ : ℝ)
    (M R q : ℕ) (C a ρ η : ℝ) (U : Fin n → Covariate d) : ℝ :=
  4 * (cardinalGeometryEnvelope (F := D) q (bD - (M : ℝ)⁻¹) C a ρ η (max 1 (higherBandTargetScale d n N μ)) U +
    (if M < n then ordinaryFineAliasFamilyResponseSquareEnvelope (F := D) (ordinaryFineAliasTargetSet d D ℓ N μ)
      M R q aD bD c0 C a ρ η ℓ (fun r => higherBandTargetScale d r N μ) U else 0) +
    (if M < n then finePairAliasGeometryEnvelope (aD + (M : ℝ)⁻¹) (bD - (M : ℝ)⁻¹) ℓ N M q C a ρ η U else 0) +
    fineFieldGeometryEnvelope (aD + (M : ℝ)⁻¹) (bD - (M : ℝ)⁻¹) ℓ N M q C a ρ η U)

theorem completeSourceHigherGeometryEnvelope_nonneg {d n D : ℕ} (aD bD c0 ℓ N μ : ℝ)
    (M R q : ℕ) (C a ρ η : ℝ) (U : Fin n → Covariate d) :
    0 ≤ completeSourceHigherGeometryEnvelope (D := D) aD bD c0 ℓ N μ M R q C a ρ η U := by
  unfold completeSourceHigherGeometryEnvelope
  have hA := cardinalGeometryEnvelope_nonneg (F := D) q (bD - (M : ℝ)⁻¹) C a ρ η (max 1 (higherBandTargetScale d n N μ)) U
  have hB := ordinaryFineAliasFamilyResponseSquareEnvelope_nonneg (F := D) (ordinaryFineAliasTargetSet d D ℓ N μ) M R q aD bD c0 C a ρ η ℓ (fun r => higherBandTargetScale d r N μ) U
  have hP := finePairAliasGeometryEnvelope_nonneg (aD + (M : ℝ)⁻¹) (bD - (M : ℝ)⁻¹) ℓ N M q C a ρ η U
  have hF := fineFieldGeometryEnvelope_nonneg (aD + (M : ℝ)⁻¹) (bD - (M : ℝ)⁻¹) ℓ N M q C a ρ η U
  split_ifs <;> positivity

theorem ordinaryFineAliasFamilyResponseSquareEnvelope_integrable {d n F : ℕ}
    (hd : 5 ≤ d) (I : Finset ℕ) (M R q : ℕ) (ad bd c0 C a ρ η L : ℝ)
    (T : ℕ → ℝ) (hL : 1 ≤ L) (hI : ∀ r ∈ I, 2 ≤ r ∧ L ≤ T r) :
    Integrable (ordinaryFineAliasFamilyResponseSquareEnvelope (d := d) (n := n) (F := F)
      I M R q ad bd c0 C a ρ η L T) (fullSpatialPatchDesign d n) := by
  let f (r : ℕ) (U : Fin n → Covariate d) :=
    ordinaryFineAliasAmplitudeFactor n M R q ad bd c0 C a ρ η * ordinaryFineAliasGeometryKernel (F := F) r L (T r) U
  have hm (r) (hr : r ∈ I) : Measurable (f r) :=
    (ordinaryFineAliasGeometryKernel_measurable r hL (hL.trans (hI r hr).2)).const_mul _
  have hi (r) (hr : r ∈ I) : Integrable (fun U => f r U ^ 2) (fullSpatialPatchDesign d n) := by
    convert (ordinaryFineAliasKernel_sum_square_integrable_and_le (F := F) (n := n) hd (hI r hr).1 hL
      (hL.trans (hI r hr).2) (hI r hr).2).1.const_mul (ordinaryFineAliasAmplitudeFactor n M R q ad bd c0 C a ρ η ^ 2) using 1
    funext U; exact mul_pow _ _ 2
  have hs : Integrable (fun U => (∑ r ∈ I, f r U) ^ 2) (fullSpatialPatchDesign d n) :=
    (finite_sum_abs_square_integrable (fullSpatialPatchDesign d n) I f hm hi).mono'
      ((Finset.measurable_sum I hm).pow_const 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun U => by
        simpa only [Real.norm_eq_abs, abs_sq, sq_abs] using
          (sq_le_sq₀ (abs_nonneg _) (Finset.sum_nonneg fun _ _ => abs_nonneg _)).mpr (Finset.abs_sum_le_sum_abs (fun r => f r U) I))
  exact hs.const_mul ((3 : ℝ) ^ n)

theorem completeSourceHigherGeometryEnvelope_integrable {d n D : ℕ} [NeZero d]
    (hd : 5 ≤ d) (hn : 2 ≤ n) (aD bD c0 ℓ N μ : ℝ) (M R q : ℕ) (C a ρ η : ℝ)
    (hℓ : 1 ≤ ℓ) (hN : ℓ ≤ N) :
    Integrable (completeSourceHigherGeometryEnvelope (d := d) (n := n) (D := D)
      aD bD c0 ℓ N μ M R q C a ρ η) (fullSpatialPatchDesign d n) := by
  have hA := (cardinalGeometryEnvelope_integrable_and_le (F := D) hd hn q (bD - (M : ℝ)⁻¹) C a ρ η
    (T := max 1 (higherBandTargetScale d n N μ)) (le_max_left _ _)).1
  have hB := ordinaryFineAliasFamilyResponseSquareEnvelope_integrable (n := n) (F := D) hd
    (ordinaryFineAliasTargetSet d D ℓ N μ) M R q aD bD c0 C a ρ η ℓ (fun r => higherBandTargetScale d r N μ) hℓ
    fun r hr => ⟨by have := (Finset.mem_filter.mp hr).2.1; omega, (Finset.mem_filter.mp hr).2.2.le⟩
  have hP := (finePairAliasGeometryEnvelope_integrable_and_le (d := d) (n := n) (by omega)
    (aD + (M : ℝ)⁻¹) (bD - (M : ℝ)⁻¹) ℓ N (zero_lt_one.trans_le hℓ) hN M q C a ρ η).1
  have hF := (fineFieldGeometryEnvelope_integrable_and_le (d := d) (n := n) (by omega)
    (aD + (M : ℝ)⁻¹) (bD - (M : ℝ)⁻¹) ℓ N (zero_lt_one.trans_le hℓ) M q C a ρ η).1
  unfold completeSourceHigherGeometryEnvelope
  split_ifs
  · exact (((hA.add hB).add hP).add hF).const_mul 4
  · simpa only [Pi.add_apply, add_zero] using (hA.add hF).const_mul 4

def completeSourceGeometryEnvelope {d : ℕ} (D M R q : ℕ)
    (aD bD c0 ell N mu C a rho eta Chi Bl : ℝ) : (n : ℕ) → (Fin n → Covariate d) → ℝ
  | 0, _ => 0
  | 1, _ => 0
  | 2, U => finePairCountTwoGeometryEnvelope (bD - (M : ℝ)⁻¹) a rho eta N U
  | n + 3, U => if n + 3 ≤ D then
      completeSourceHigherGeometryEnvelope (D := D) aD bD c0 ell N mu M R q C a rho eta U
    else (3 * Chi ^ 2) ^ (n + 3) * eta ^ 4 * (Bl + 1) ^ 2

theorem completeSourceGeometryEnvelope_nonneg {d : ℕ} (D M R q : ℕ)
    (aD bD c0 ell N mu C a rho eta Chi Bl : ℝ) (n : ℕ) (U : Fin n → Covariate d) :
    0 ≤ completeSourceGeometryEnvelope D M R q aD bD c0 ell N mu C a rho eta Chi Bl n U := by
  rcases n with _ | _ | _ | n
  · norm_num [completeSourceGeometryEnvelope]
  · norm_num [completeSourceGeometryEnvelope]
  · exact finePairCountTwoGeometryEnvelope_nonneg _ _ _ _ _ U
  · simp only [completeSourceGeometryEnvelope]; split_ifs
    · exact completeSourceHigherGeometryEnvelope_nonneg _ _ _ _ _ _ _ _ _ _ _ _ _ _
    · positivity

theorem completeSourceGeometryEnvelope_integrable {d : ℕ} [NeZero d] (hd : 5 ≤ d)
    (D M R q : ℕ) (aD bD c0 ell N mu C a rho eta Chi Bl : ℝ)
    (hell : 1 ≤ ell) (hN : ell ≤ N) (n : ℕ) :
    Integrable (completeSourceGeometryEnvelope (d := d) D M R q aD bD c0 ell N mu C a rho eta Chi Bl n)
      (fullSpatialPatchDesign d n) := by
  rcases n with _ | _ | _ | n
  · exact integrable_zero _ _ _
  · exact integrable_zero _ _ _
  · exact (finePairCountTwoGeometryEnvelope_integrable_and_le (by omega) _ _ _ _ (zero_lt_one.trans_le (hell.trans hN))).1
  · change Integrable (fun U : Fin (n + 3) → Covariate d => if n + 3 ≤ D then
      completeSourceHigherGeometryEnvelope (D := D) aD bD c0 ell N mu M R q C a rho eta U
      else (3 * Chi ^ 2) ^ (n + 3) * eta ^ 4 * (Bl + 1) ^ 2) (fullSpatialPatchDesign d (n + 3))
    split_ifs
    · exact completeSourceHigherGeometryEnvelope_integrable hd (by omega) _ _ _ _ _ _ _ _ _ _ _ _ _ hell hN
    · exact integrable_const _

theorem completeSourceGeometryEnvelope_pair_integral_le {d : ℕ} (D M R q : ℕ)
    (aD bD c0 ell N mu C a rho eta Chi Bl : ℝ) (hd : 0 < d) (hN : 0 < N) :
    (∫ U, completeSourceGeometryEnvelope (d := d) D M R q aD bD c0 ell N mu C a rho eta Chi Bl 2 U
      ∂fullSpatialPatchDesign d 2) ≤ 9 * finePairCountTwoSpatialBudget d (bD - (M : ℝ)⁻¹) a rho eta N :=
  (finePairCountTwoGeometryEnvelope_integrable_and_le hd _ _ _ _ hN).2

theorem completeSourceGeometryEnvelope_exterior_integral {d : ℕ} (D M R q n : ℕ)
    (aD bD c0 ell N mu C a rho eta Chi Bl : ℝ) (hn : D < n + 3) :
    (∫ U, completeSourceGeometryEnvelope (d := d) D M R q aD bD c0 ell N mu C a rho eta Chi Bl (n + 3) U
      ∂fullSpatialPatchDesign d (n + 3)) = (3 * (2 : ℝ) ^ d * Chi ^ 2) ^ (n + 3) * eta ^ 4 * (Bl + 1) ^ 2 := by
  simp only [completeSourceGeometryEnvelope, ite_eq_right (not_le.mpr hn), integral_const,
    fullSpatialPatchDesign_real_univ, smul_eq_mul]
  rw [pow_mul, mul_pow]; ring

theorem fineFieldGeometryEnvelope_count_three {d : ℕ} (ad bd T0 N : ℝ) (M q : ℕ) (C a rho eta : ℝ)
    (U : Fin 3 → Covariate d) : fineFieldGeometryEnvelope ad bd T0 N M q C a rho eta U = 0 := by
  have hs : ((Finset.univ : Finset (Fin 3)).powerset).filter (fun S => 4 ≤ S.card ∧ Even S.card) = ∅ :=
    Finset.eq_empty_iff_forall_notMem.mpr fun S hS => by
      have hcard := Finset.card_le_card (Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1)
      simp only [Finset.card_univ, Fintype.card_fin] at hcard; have := (Finset.mem_filter.mp hS).2.1; omega
  unfold fineFieldGeometryEnvelope; rw [hs]; simp

private def higherBandFirstAction {d n : ℕ} (ad bd lam L T : ℝ) (r m D q : ℕ)
    (C : ℝ) (fine : Bool) (U : Fin n → Covariate d) (p : Fin n → ℝ)
    (c : HighFrameIndex d D → ℝ) (Φ : (HighFrameIndex d D → ℝ) → ℝ) : ℝ :=
  ∫ᵛ e, highPacketObservable ad bd m r D q C c
    (fun ζ z eps => ∏ i, localDensityReset ad bd r z eps p
      (fun i l => higherBandCarrierFactor d r lam fine ζ l (U i)) i) Φ e
    ∂<•higherBandSignedRow d r m D q ad bd C lam L T fine

private def singletonFirstAction {d n : ℕ} (ad bd : ℝ) (D q : ℕ) (C : ℝ)
    (p : Fin n → ℝ) (c : HighFrameIndex d D → ℝ) (Φ : (HighFrameIndex d D → ℝ) → ℝ) : ℝ :=
  ∫ᵛ e, highPacketObservable ad bd D 1 D q C c
    (fun _ z eps => ∏ i, localDensityReset ad bd 1 z eps p (fun _ _ => 1) i) Φ e
    ∂<•highPacketSignedMeasure (Measure.dirac ()) ad bd D 1 D q C (fun _ => finePairUnitMatrix d D)

private def completeSourceSignedFirstAction {d n : ℕ} (ad bd lam ℓ N μ : ℝ)
    (D M q : ℕ) (C : ℝ) (U : Fin n → Covariate d) (p : Fin n → ℝ)
    (c : HighFrameIndex d D → ℝ) (Φ : (HighFrameIndex d D → ℝ) → ℝ) : ℝ :=
  finePairThreeRowFirstAction ad bd ℓ N D M q C U p c Φ + singletonFirstAction ad bd D q C p c Φ +
    ∑ i : HigherBandFamilyIndex d D M q ad bd C lam ℓ N μ,
      higherBandFirstAction ad bd lam ℓ (higherBandFamilyUpper d ℓ N μ i.val)
        (higherBandFamilyTarget i.val) (higherBandFamilyGuardDegree M i.val) D q C i.val.2 U p c Φ

private def completeSourceRawNumerator {d n : ℕ} (ad bd lam ℓ N μ : ℝ)
    (D M q : ℕ) (C a V η : ℝ) (U : Fin n → Covariate d) (p g w : Fin n → ℝ)
    (c : HighFrameIndex d D → ℝ) (y : Fin n → Fin 3) : ℝ :=
  completeSourceSignedFirstAction ad bd lam ℓ N μ D M q C U p c
    (fun v => highResponseProduct a V η g w (fun i => highFrameFeature (U i)) v y) -
    η ^ 2 * (∏ i, p i) * ∑ i, (w i) ^ 2 *
      highResponseVarianceTerm a V η g w (fun i => highFrameFeature (U i)) c y i

private theorem higherBandFirstAction_count_expansion {d n : ℕ}
    (ad bd lam L T : ℝ) (ha : 0 < ad) (hab : ad < bd) (hT : 1 ≤ T)
    (r m D q : ℕ) (hr : 1 ≤ r) (hD : 1 ≤ D) (hnD : n ≤ D) (C : ℝ) (fine : Bool)
    (U : Fin n → Covariate d) (hU : ∀ i j, |U i j| ≤ 2) (p : Fin n → ℝ) (hp : ∀ i, p i ∈ Icc ad bd)
    (c : HighFrameIndex d D → ℝ) (Φ : (HighFrameIndex d D → ℝ) → ℝ) :
    higherBandFirstAction ad bd lam L T r m D q C fine U p c Φ =
      densityCountCoefficient ad bd m r n *
        ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard r, (∏ i ∈ S, p i) *
          responseMatrixAction q C
            (separatedSubsetMatrix (higherBandCarrierMeasure d r L T fine) r
              (fun ζ i l => higherBandCarrierFactor d r lam fine ζ l (U i))
              (higherBandCarrierAmplitude d r D lam fine) S) c Φ := by
  letI := higherBandCarrierMeasure_finite d r L T hT fine
  have hm (i : Fin n) (l : Fin r) : Measurable (fun ζ => higherBandCarrierFactor d r lam fine ζ l (U i)) :=
    (higherBandCarrierFactor_joint_measurable d r lam fine l).comp (measurable_id.prodMk measurable_const)
  have hG (z : ℝ) (eps : Fin r → ℝ) : Measurable (fun ζ => ∏ i, localDensityReset ad bd r z eps p
      (fun i l => higherBandCarrierFactor d r lam fine ζ l (U i)) i) :=
    Finset.measurable_fun_prod _ fun i _ =>
      measurable_const.add ((Finset.measurable_fun_sum _ fun l _ => (hm i l).const_mul (eps l)).const_mul _)
  have hb (ζ : HigherBandCarrier d r fine) (e : HighDensityMarkIndex m r D) (i : Fin n) :
      |localDensityReset ad bd r (densityPacketAtom ad bd m r D e).1 (densityPacketAtom ad bd m r D e).2 p
        (fun i l => higherBandCarrierFactor d r lam fine ζ l (U i)) i| ≤ bd := by
    have he := densityPacketAtom_mem ad bd hab.le m r D e
    have hh := localDensityReset_mem_interval ad bd ha hab r hr _ he.1 _ he.2 p
      (fun i l => higherBandCarrierFactor d r lam fine ζ l (U i)) i (hp i)
      (fun l => higherBandCarrierFactor_bound d r lam fine ζ l (U i) (hU i))
    rw [abs_of_nonneg (ha.le.trans hh.1)]; exact hh.2
  rw [show higherBandFirstAction ad bd lam L T r m D q C fine U p c Φ =
      highSeparatedPacketAction (higherBandCarrierMeasure d r L T fine) ad bd m r D q C
        (higherBandCarrierAmplitude d r D lam fine) c
        (fun ζ z eps => ∏ i, localDensityReset ad bd r z eps p (fun i l => higherBandCarrierFactor d r lam fine ζ l (U i)) i) Φ from
    highPacketSignedMeasure_factor_integral _ ad bd m r D q C _ (higherBandCarrierAmplitude_measurable d r D lam fine)
      (higherBandCarrierAmplitude_cost_integrable d r D lam L T hT fine) c _ hG (bd ^ n) (pow_nonneg (ha.trans hab).le n)
      (fun ζ e => finite_density_product_abs_bound _ bd (ha.trans hab).le (hb ζ e)) Φ
      (finePairResponseAtomBound q C c Φ) (finePairResponseAtomBound_le q C c Φ)]
  simpa only [Finset.card_univ, Fintype.card_fin] using
    highSeparatedPacketAction_row (higherBandCarrierMeasure d r L T fine) ad bd ha hab m r D q hr hD Finset.univ
      (by simpa using hnD) p _ hm (fun ζ i l => higherBandCarrierFactor_bound d r lam fine ζ l (U i) (hU i)) C _
      (higherBandCarrierAmplitude_measurable d r D lam fine) (higherBandCarrierAmplitude_cost_integrable d r D lam L T hT fine) c Φ

private theorem higherBandFirstAction_actual_count_expansion {d n : ℕ}
    (ad bd lam L T : ℝ) (ha : 0 < ad) (hab : ad < bd) (hlam : 0 ≤ lam) (hL : 0 < L) (hT : 1 ≤ T)
    (r m D q : ℕ) (hr : 2 ≤ r) (hD : 1 ≤ D) (hnD : n ≤ D) (C : ℝ) (fine : Bool)
    (U : Fin n → Covariate d) (hU : ∀ i j, |U i j| ≤ 2) (p : Fin n → ℝ) (hp : ∀ i, p i ∈ Icc ad bd)
    (c : HighFrameIndex d D → ℝ) (Φ : (HighFrameIndex d D → ℝ) → ℝ) :
    higherBandFirstAction ad bd lam L T r m D q C fine U p c Φ =
      densityCountCoefficient ad bd m r n *
        ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard r, (∏ i ∈ S, p i) *
          responseMatrixAction q C (if fine then globalCardinalBandMatrix lam L T (spatialSubsetConfiguration S U)
            else integratedCardinalMatrix lam T (spatialSubsetConfiguration S U)) c Φ := by
  rw [higherBandFirstAction_count_expansion ad bd lam L T ha hab hT r m D q (by omega) hD hnD C fine U hU p hp c Φ]
  refine congrArg _ (Finset.sum_congr rfl fun S hS => ?_)
  have he := (Finset.mem_powersetCard.mp hS).2; subst r
  have hsym (z : CardinalSeparatedMark d S.card) :
      densitySeparatedSym S.card (fun i l => cardinalSeparatedFactor lam z l (U i)) S =
      cardinalSeparatedSymmetricFactor lam z (spatialSubsetConfiguration S U) := by
    let e : Fin S.card ≃ S := ((Fintype.equivFin S).trans (finCongr (Fintype.card_coe S))).symm
    rw [densitySeparatedSym_eq_permutation_average S.card _ S e]; unfold cardinalSeparatedSymmetricFactor
    congr 1
    exact Fintype.sum_equiv (Equiv.inv (Equiv.Perm (Fin S.card))) _ _ fun τ => by
      have h := Equiv.prod_comp τ (fun l => cardinalSeparatedFactor lam z l (U (e (τ.symm l)).val))
      simp only [Equiv.symm_apply_apply] at h; exact h
  have hmat : separatedSubsetMatrix (higherBandCarrierMeasure d S.card L T fine) S.card
      (fun ζ i l => higherBandCarrierFactor d S.card lam fine ζ l (U i))
      (higherBandCarrierAmplitude d S.card D lam fine) S =
      if fine then globalCardinalBandMatrix lam L T (spatialSubsetConfiguration S U)
      else integratedCardinalMatrix lam T (spatialSubsetConfiguration S U) := by
    funext β β'; cases fine
    · change (∫ z, densitySeparatedSym S.card (fun i l => cardinalSeparatedFactor lam z l (U i)) S *
        cardinalSeparatedAmplitude lam z β β' ∂cardinalSeparatedMeasure d S.card T) = _
      simp_rw [hsym]; exact (integrated_cardinal_symmetric_separated_exact lam hlam hT _ (fun l => hU _) β β').symm
    · change (∫ z, densitySeparatedSym S.card (fun i l => cardinalSeparatedFactor lam z.2 l (U i)) S *
        cardinalBandAmplitude lam z β β' ∂cardinalBandMeasure d S.card L T) = _
      simp_rw [hsym]; exact (integrated_cardinal_actual_band_separated_exact hr lam hlam hL hT _ (fun l => hU _) β β').symm
  rw [hmat]

private theorem higherBandFirstAction_target_count {d n : ℕ} (ad bd lam L T : ℝ)
    (ha : 0 < ad) (hab : ad < bd) (hlam : 0 ≤ lam) (hL : 0 < L) (hT : 1 ≤ T)
    (m D q : ℕ) (hn : 2 ≤ n) (hD : 1 ≤ D) (hnD : n ≤ D) (hnm : n ≤ m)
    (C : ℝ) (fine : Bool) (U : Fin n → Covariate d) (hU : ∀ i j, |U i j| ≤ 2)
    (p : Fin n → ℝ) (hp : ∀ i, p i ∈ Icc ad bd) (c : HighFrameIndex d D → ℝ) (Φ : (HighFrameIndex d D → ℝ) → ℝ) :
    higherBandFirstAction ad bd lam L T n m D q C fine U p c Φ =
      (∏ i, p i) * responseMatrixAction q C (if fine then globalCardinalBandMatrix lam L T U else integratedCardinalMatrix lam T U) c Φ := by
  rw [higherBandFirstAction_actual_count_expansion ad bd lam L T ha hab hlam hL hT n m D q hn hD hnD C fine U hU p hp c Φ,
    densityCountCoefficient_exact ad bd ha hab m n n (by omega) le_rfl hnm]
  have hS : (Finset.univ : Finset (Fin n)).powersetCard n = {Finset.univ} := by
    simpa using Finset.powersetCard_self (Finset.univ : Finset (Fin n))
  have hfull (T' : ℝ) (β β' : HighFrameIndex d D) :
      integratedCardinalMatrix lam T' (spatialSubsetConfiguration Finset.univ U) β β' = integratedCardinalMatrix lam T' U β β' := by
    let S : Finset (Fin n) := Finset.univ; let h : S.card = n := by simp [S]
    let e : Fin S.card ≃ S := (finCongr (Fintype.card_coe S).symm).trans (Fintype.equivFin S).symm
    let τ : Equiv.Perm (Fin n) := ((finCongr h).symm.trans e).trans ⟨Subtype.val, fun j => ⟨j, Finset.mem_univ j⟩, fun _ => rfl, fun _ => rfl⟩
    have hc : spatialSubsetConfiguration S U = (U ∘ τ) ∘ finCongr h := funext fun _ => rfl
    rw [hc, show ∀ {m' : ℕ} (hm : m' = n), integratedCardinalMatrix lam T' ((U ∘ τ) ∘ finCongr hm) β β' = integratedCardinalMatrix lam T' (U ∘ τ) β β'
      from fun hm => by subst hm; rfl]
    exact integrated_cardinal_matrix_perm τ lam T' U β β'
  simp only [ite_true, hS, Finset.sum_singleton, one_mul]
  congr 2; funext β β'; cases fine <;> simp only [Bool.false_eq_true, ite_false, ite_true, globalCardinalBandMatrix, hfull]

private theorem higherBandFirstAction_zero_other_count {d n : ℕ}
    (ad bd lam L T : ℝ) (ha : 0 < ad) (hab : ad < bd) (hT : 1 ≤ T)
    (r m D q : ℕ) (hr : 1 ≤ r) (hD : 1 ≤ D) (hnD : n ≤ D) (hnm : n ≤ m) (hne : n ≠ r)
    (C : ℝ) (fine : Bool) (U : Fin n → Covariate d) (hU : ∀ i j, |U i j| ≤ 2)
    (p : Fin n → ℝ) (hp : ∀ i, p i ∈ Icc ad bd) (c : HighFrameIndex d D → ℝ) (Φ : (HighFrameIndex d D → ℝ) → ℝ) :
    higherBandFirstAction ad bd lam L T r m D q C fine U p c Φ = 0 := by
  rw [higherBandFirstAction_count_expansion ad bd lam L T ha hab hT r m D q hr hD hnD C fine U hU p hp c Φ]
  by_cases hnr : n < r
  · rw [Finset.powersetCard_eq_empty.mpr (by simpa using hnr), Finset.sum_empty, mul_zero]
  · rw [densityCountCoefficient_exact ad bd ha hab m r n hr (by omega) hnm, ite_eq_right hne, zero_mul]

private theorem singletonFirstAction_eq_packet {d n : ℕ}
    (ad bd : ℝ) (ha : 0 < ad) (hab : ad < bd) (D q : ℕ) (C : ℝ)
    (p : Fin n → ℝ) (hp : ∀ i, p i ∈ Icc ad bd) (c : HighFrameIndex d D → ℝ) (Φ : (HighFrameIndex d D → ℝ) → ℝ) :
    singletonFirstAction ad bd D q C p c Φ =
      highSeparatedPacketAction (Measure.dirac ()) ad bd D 1 D q C (fun _ => finePairUnitMatrix d D) c
        (fun _ z eps => ∏ i, localDensityReset ad bd 1 z eps p (fun _ _ => 1) i) Φ := by
  have hb (e : HighDensityMarkIndex D 1 D) (i : Fin n) :
      |localDensityReset ad bd 1 (densityPacketAtom ad bd D 1 D e).1 (densityPacketAtom ad bd D 1 D e).2 p (fun _ _ => 1) i| ≤ bd := by
    have he := densityPacketAtom_mem ad bd hab.le D 1 D e
    have hh := localDensityReset_mem_interval ad bd ha hab 1 (by norm_num) _ he.1 _ he.2 p (fun _ _ => 1) i (hp i) (fun _ => by norm_num)
    rw [abs_of_nonneg (ha.le.trans hh.1)]; exact hh.2
  exact highPacketSignedMeasure_factor_integral (Z := Unit) (ι := HighFrameIndex d D) (Measure.dirac ()) ad bd D 1 D q C
    (fun _ => finePairUnitMatrix d D) (fun _ _ => measurable_const) (integrable_const _) c
    (fun (_ : Unit) z eps => ∏ i, localDensityReset ad bd 1 z eps p (fun _ _ => 1) i) (fun _ _ => measurable_const)
    (bd ^ n) (pow_nonneg (ha.trans hab).le n) (fun _ e => finite_density_product_abs_bound _ bd (ha.trans hab).le (hb e))
    Φ (finePairResponseAtomBound q C c Φ) (finePairResponseAtomBound_le q C c Φ)

private theorem singletonFirstAction_zero_other_count {d n : ℕ}
    (ad bd : ℝ) (ha : 0 < ad) (hab : ad < bd) (D q : ℕ) (hD : 1 ≤ D) (hnD : n ≤ D) (hne : n ≠ 1) (C : ℝ)
    (p : Fin n → ℝ) (hp : ∀ i, p i ∈ Icc ad bd) (c : HighFrameIndex d D → ℝ) (Φ : (HighFrameIndex d D → ℝ) → ℝ) :
    singletonFirstAction ad bd D q C p c Φ = 0 := by
  rw [singletonFirstAction_eq_packet ad bd ha hab D q C p hp c Φ]
  by_cases hn : n = 0
  · subst n; unfold highSeparatedPacketAction
    simp_rw [densityPacketAction_mul_right, density_packet_product_zero_of_small_count (Finset.univ : Finset (Fin 0))
      ad bd ha hab D 1 D (by norm_num) hD (by simp) (by simp) p (fun _ _ => 1), zero_mul]; exact integral_zero _ _
  simpa only [Finset.card_univ, Fintype.card_fin, ite_eq_right hne] using
    highSeparatedPacketAction_count_selector (Measure.dirac ()) ad bd ha hab D 1 D q (by norm_num) hD
      (Finset.univ : Finset (Fin n)) (by simpa using hnD) (by simpa using hnD) (by simpa using (show 1 ≤ n by omega)) p
      (fun _ : Unit => fun _ _ => (1 : ℝ)) (fun _ _ => measurable_const) (fun _ _ _ => by norm_num) C
      (fun _ => finePairUnitMatrix d D) (fun _ _ => measurable_const) (integrable_const _) c Φ

private theorem ordinaryPairPacket_zero_other_count {ι Z : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι] [MeasurableSpace Z] {n : ℕ} (hn : 3 ≤ n)
    (σ : Measure Z) [IsFiniteMeasure σ] (a b : ℝ) (ha : 0 < a) (hab : a < b)
    (m D q : ℕ) (hnm : n ≤ m) (hnD : n ≤ D) (C : ℝ)
    (A : Z → ι → ι → ℝ) (hA : ∀ i j, Measurable (fun ζ => A ζ i j))
    (hcost : Integrable (separatedMatrixCost A) σ) (c : ι → ℝ)
    (p : Fin n → ℝ) (hp : ∀ i, p i ∈ Icc a b) (ψ : Z → Fin n → ℝ)
    (hmψ : ∀ i, Measurable (fun ζ => ψ ζ i)) (hbψ : ∀ ζ i, |ψ ζ i| ≤ 1) (Φ : (ι → ℝ) → ℝ) :
    (∫ᵛ e, highPacketObservable a b m 2 D q C c
      (fun ζ z eps => ∏ i, localDensityReset a b 2 z eps p (fun i _ => ψ ζ i) i) Φ e
      ∂<•highPacketSignedMeasure σ a b m 2 D q C A) = 0 := by
  rw [highPacketSignedMeasure_factor_integral σ a b m 2 D q C A hA hcost c _
    (fun z eps => Finset.measurable_fun_prod _ fun i _ => ordinaryPairReset_measurable a b p ψ hmψ z eps i)
    (b ^ n) (pow_nonneg (ha.trans hab).le n)
    (fun ζ e => finite_density_product_abs_bound _ b (ha.trans hab).le (ordinaryPairReset_atom_abs_le a b ha hab m D p hp (ψ ζ) (hbψ ζ) e))
    Φ (finePairResponseAtomBound q C c Φ) (finePairResponseAtomBound_le q C c Φ)]
  simpa only [Finset.card_univ, Fintype.card_fin, ite_eq_right (show n ≠ 2 by omega)] using
    highSeparatedPacketAction_count_selector σ a b ha hab m 2 D q (by omega) (by omega)
      (Finset.univ : Finset (Fin n)) (by simpa using hnD) (by simpa using hnm) (by simpa using (show 2 ≤ n by omega)) p
      (fun ζ i _ => ψ ζ i) (fun i _ => hmψ i) (fun ζ i _ => hbψ ζ i) C A hA hcost c Φ

private theorem completeSourceRawNumerator_higher_components {d n : ℕ} [NeZero d]
    (ad bd lam ℓ N μ : ℝ) (haD : 0 < ad) (hab : ad < bd) (hlam : 0 ≤ lam) (hℓ : 1 ≤ ℓ)
    (D M q : ℕ) (hn : 3 ≤ n) (hnD : n ≤ D)
    (hnu : ∀ j : Fin (D - 2), 0 < higherBandTargetScale d (j.val + 3) N μ)
    (hFine : ∀ j : Fin (D - 2), ℓ < higherBandTargetScale d (j.val + 3) N μ → j.val + 3 ≤ M)
    (C a V η : ℝ) (hC : C ≠ 0) (U : Fin n → Covariate d) (hU : ∀ i l, |U i l| ≤ 2)
    (p g w : Fin n → ℝ) (hp : ∀ i, p i ∈ Icc ad bd) (c : HighFrameIndex d D → ℝ) (y : Fin n → Fin 3) :
    completeSourceRawNumerator ad bd lam ℓ N μ D M q C a V η U p g w c y =
      highCardinalRawNumerator ad bd lam (max 1 (higherBandTargetScale d n N μ)) D D q C a V η U p g w c y +
      (if M < n then ordinaryFineAliasFamilyRawAction (ordinaryFineAliasTargetSet d D ℓ N μ)
        ad bd lam ℓ (fun r => higherBandTargetScale d r N μ) M q C a V η U p g w c y else 0) +
      (if M < n then finePairPairAliasAction ad bd ℓ N M q C U p c
        (fun v => highResponseProduct a V η g w (fun i => highFrameFeature (U i)) v y) else 0) +
      finePairEvenFieldAction ad bd ℓ N M q C U p c
        (fun v => highResponseProduct a V η g w (fun i => highFrameFeature (U i)) v y) := by
  let Φ (v : HighFrameIndex d D → ℝ) := highResponseProduct a V η g w (fun i => highFrameFeature (U i)) v y
  have hD1 : 1 ≤ D := by omega
  have hℓ0 : 0 < ℓ := by linarith
  have hu : finePairUnitFirstAction ad bd D q C p c Φ = 0 :=
    ordinaryPairPacket_zero_other_count hn (Measure.dirac ()) ad bd haD hab D D q hnD hnD C
      (fun _ => finePairUnitMatrix d D) (fun _ _ => measurable_const) (integrable_const _) c p hp
      (fun _ _ => 1) (fun _ => measurable_const) (fun _ _ => by norm_num) Φ
  have hc : finePairCoarseFirstAction ad bd ℓ D q C U p c Φ = 0 :=
    ordinaryPairPacket_zero_other_count hn _ ad bd haD hab D D q hnD hnD C _
      (finePairTimeMatrix_measurable d _) (finePairTimeMatrix_cost_integrable d 0 ℓ _) c p hp
      (fun ζ i => finePairTimeFieldValue ζ (U i))
      (fun i => (boundedHyperplaneFieldValue_section_measurable d (U i)).comp measurable_snd)
      (fun ζ i => (finePairTimeFieldValue_abs ζ (U i)).le) Φ
  have hsing := singletonFirstAction_zero_other_count ad bd haD hab D q hD1 hnD (by omega) C p hp c Φ
  let coarseA (r : ℕ) := higherBandFirstAction ad bd lam ℓ (min ℓ (higherBandTargetScale d r N μ)) r D D q C false U p c Φ
  let fineA (r : ℕ) := if ℓ < higherBandTargetScale d r N μ then
    higherBandFirstAction ad bd lam ℓ (higherBandTargetScale d r N μ) r M D q C true U p c Φ else 0
  have hfam : (∑ i : HigherBandFamilyIndex d D M q ad bd C lam ℓ N μ,
      higherBandFirstAction ad bd lam ℓ (higherBandFamilyUpper d ℓ N μ i.val)
        (higherBandFamilyTarget i.val) (higherBandFamilyGuardDegree M i.val) D q C i.val.2 U p c Φ) =
      (∑ j : Fin (D - 2), coarseA (j.val + 3)) + (∑ j : Fin (D - 2), fineA (j.val + 3)) := by
    let F (i : Fin (D - 2) × Bool) (e : HigherBandRowMark d (higherBandFamilyTarget i) (higherBandFamilyGuardDegree M i) D q i.2) :=
      highPacketObservable ad bd (higherBandFamilyGuardDegree M i) (higherBandFamilyTarget i) D q C c
        (fun ζ z eps => ∏ j, localDensityReset ad bd (higherBandFamilyTarget i) z eps p
          (fun j l => higherBandCarrierFactor d (higherBandFamilyTarget i) lam i.2 ζ l (U j)) j) Φ e
    change (∑ i : HigherBandFamilyIndex d D M q ad bd C lam ℓ N μ,
      higherBandFamilyRowIntegral d D M q ad bd C lam ℓ N μ F i.val) = _
    rw [higherBandFamily_signedIntegral_sum_eq_physical d D M q ad bd C lam ℓ N μ hℓ hnu hFine F, Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, higherBandFamilyTarget, higherBandFamilyUpper, higherBandFamilyGuardDegree,
      Bool.false_eq_true, ite_false, ite_true, coarseA, fineA, higherBandFirstAction, Finset.sum_add_distrib, F]
    exact add_comm _ _
  let b : Fin (D - 2) := ⟨n - 3, by omega⟩; have hb : b.val + 3 = n := by dsimp [b]; omega
  have hnuN : 0 < higherBandTargetScale d n N μ := by simpa only [hb] using hnu b
  have hFineN : ℓ < higherBandTargetScale d n N μ → n ≤ M := by simpa only [hb] using hFine b
  have hcSum : (∑ j : Fin (D - 2), coarseA (j.val + 3)) = coarseA n := by
    rw [Finset.sum_eq_single b (fun j _ hj => by
      have hne : n ≠ j.val + 3 := fun h => hj (Fin.ext (by dsimp [b]; omega))
      dsimp [coarseA]
      by_cases hT : 1 ≤ min ℓ (higherBandTargetScale d (j.val + 3) N μ)
      · exact higherBandFirstAction_zero_other_count ad bd lam ℓ _ haD hab hT (j.val + 3) D D q (by omega) hD1 hnD hnD hne C false U hU p hp c Φ
      · unfold higherBandFirstAction; rw [higherBand_coarse_below_one_signed_zero d (j.val + 3) D D q ad bd C lam ℓ _ (lt_min hℓ0 (hnu j)) (not_le.mp hT)]; simp)
      (fun hb' => False.elim (hb' (Finset.mem_univ b))), hb]
  have hfSum : (∑ j : Fin (D - 2), fineA (j.val + 3)) = fineA n + ∑ j : Fin (D - 2), if j.val + 3 < n then fineA (j.val + 3) else 0 := by
    have hpt (j : Fin (D - 2)) : fineA (j.val + 3) = (if j = b then fineA n else 0) + (if j.val + 3 < n then fineA (j.val + 3) else 0) := by
      by_cases hj : j = b
      · subst j; simp [hb]
      · by_cases hlt : j.val + 3 < n
        · simp [hj, hlt]
        · have hgt : n < j.val + 3 := by have : j.val + 3 ≠ n := fun h => hj (Fin.ext (by dsimp [b]; omega)); omega
          have hz : fineA (j.val + 3) = 0 := by
            dsimp [fineA]; split_ifs with ha'
            · rw [higherBandFirstAction_count_expansion ad bd lam ℓ _ haD hab (hℓ.trans ha'.le) (j.val + 3) M D q (by omega) hD1 hnD C true U hU p hp c Φ,
                Finset.powersetCard_eq_empty.mpr (by simpa using hgt), Finset.sum_empty, mul_zero]
            · rfl
          simp [hj, hlt, hz]
    calc _ = ∑ j : Fin (D - 2), ((if j = b then fineA n else 0) + (if j.val + 3 < n then fineA (j.val + 3) else 0)) := Finset.sum_congr rfl fun j _ => hpt j
      _ = _ := by rw [Finset.sum_add_distrib]; simp
  have hmatch : coarseA n + fineA n = (∏ i, p i) * responseMatrixAction q C (integratedCardinalMatrix lam (higherBandTargetScale d n N μ) U) c Φ := by
    dsimp [coarseA, fineA]
    by_cases hT : 1 ≤ higherBandTargetScale d n N μ
    · rw [higherBandFirstAction_target_count ad bd lam ℓ (min ℓ (higherBandTargetScale d n N μ)) haD hab hlam hℓ0 (le_min hℓ hT) D D q (by omega) hD1 hnD hnD C false U hU p hp c Φ]
      by_cases ha' : ℓ < higherBandTargetScale d n N μ
      · rw [ite_eq_left ha', higherBandFirstAction_target_count ad bd lam ℓ _ haD hab hlam hℓ0 hT M D q (by omega) hD1 hnD (hFineN ha') C true U hU p hp c Φ]
        simp only [Bool.false_eq_true, ite_false, ite_true, min_eq_left ha'.le, ← mul_add, ← responseMatrixAction_matrix_add]
        congr 2; funext i j; unfold globalCardinalBandMatrix; ring
      · rw [ite_eq_right ha']; simp only [Bool.false_eq_true, ite_false, min_eq_right (le_of_not_gt ha'), add_zero]
    · have hTlt := not_le.mp hT
      unfold higherBandFirstAction
      rw [higherBand_coarse_below_one_signed_zero d n D D q ad bd C lam ℓ _ (lt_min hℓ0 hnuN) (by rw [min_eq_right (hTlt.le.trans hℓ)]; exact hTlt),
        ite_eq_right (show ¬ℓ < higherBandTargetScale d n N μ by linarith), VectorMeasure.integral_zero_vectorMeasure, add_zero]
      have hmat : (integratedCardinalMatrix lam (higherBandTargetScale d n N μ) U : HighFrameIndex d D → _ → ℝ) = fun _ _ => 0 := by
        funext i j; exact integrated_cardinal_matrix_below_one_eq_zero ⟨0, by omega⟩ lam hnuN hTlt U i j
      rw [hmat]; simp [responseMatrixAction, covarianceAction, covarianceWeight]
  have halias : (∑ j : Fin (D - 2), if j.val + 3 < n then fineA (j.val + 3) else 0) =
      if M < n then ordinaryFineAliasFamilyRawAction (ordinaryFineAliasTargetSet d D ℓ N μ) ad bd lam ℓ
        (fun r => higherBandTargetScale d r N μ) M q C a V η U p g w c y else 0 := by
    have h1 : (∑ j : Fin (D - 2), if j.val + 3 < n then fineA (j.val + 3) else 0) =
        ∑ r ∈ (ordinaryFineAliasTargetSet d D ℓ N μ).filter (· < n),
          ordinaryFineAliasRawAction ad bd lam ℓ (higherBandTargetScale d r N μ) M r q C a V η U p g w c y := by
      have hterm (j : Fin (D - 2)) : (if j.val + 3 < n then fineA (j.val + 3) else 0) =
          if j.val + 3 < n ∧ ℓ < higherBandTargetScale d (j.val + 3) N μ then
            ordinaryFineAliasRawAction ad bd lam ℓ (higherBandTargetScale d (j.val + 3) N μ) M (j.val + 3) q C a V η U p g w c y else 0 := by
        dsimp [fineA]
        by_cases h1 : j.val + 3 < n <;> by_cases h2 : ℓ < higherBandTargetScale d (j.val + 3) N μ <;> simp only [h1, h2, and_self, and_false, false_and, ite_true, ite_false]
        rw [higherBandFirstAction_actual_count_expansion ad bd lam ℓ _ haD hab hlam hℓ0 (hℓ.trans h2.le) (j.val + 3) M D q (by omega) hD1 hnD C true U hU p hp c Φ]
        simp only [ordinaryFineAliasRawAction, ite_true, Φ]
      simp_rw [hterm]; rw [← Finset.sum_filter]
      refine Finset.sum_bij (fun j _ => j.val + 3) (fun j hj => by
          have hg := (Finset.mem_filter.mp hj).2
          exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := j.isLt; omega), by omega, hg.2⟩, hg.1⟩)
        (fun _ _ _ _ he => Fin.ext (by omega))
        (fun r hr => by
          have hr' := Finset.mem_filter.mp hr; have hI := Finset.mem_filter.mp hr'.1; have hrd := Finset.mem_range.mp hI.1
          let j : Fin (D - 2) := ⟨r - 3, by omega⟩; have hj : j.val + 3 = r := by dsimp [j]; omega
          exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, by simpa only [hj] using And.intro hr'.2 hI.2.2⟩, hj⟩)
        (fun _ _ => rfl)
    rw [h1]; by_cases hMn : M < n
    · rw [ite_eq_left hMn]; unfold ordinaryFineAliasFamilyRawAction; congr 1
      refine Finset.filter_eq_self.mpr fun r hr => ?_
      have hI := Finset.mem_filter.mp hr; have hrd := Finset.mem_range.mp hI.1
      let j : Fin (D - 2) := ⟨r - 3, by omega⟩; have hj : j.val + 3 = r := by dsimp [j]; omega
      have := hFine j (by simpa only [hj] using hI.2.2); omega
    · rw [ite_eq_right hMn]; refine Finset.sum_eq_zero fun r hr => ?_
      have hf := Finset.mem_filter.mp hr; have hI := Finset.mem_filter.mp hf.1
      unfold ordinaryFineAliasRawAction
      rw [densityCountCoefficient_exact ad bd haD hab M r n (by omega) hf.2.le (le_of_not_gt hMn), ite_eq_right (by omega), zero_mul]
  have hcard : highCardinalRawNumerator ad bd lam (max 1 (higherBandTargetScale d n N μ)) D D q C a V η U p g w c y =
      (∏ i, p i) * responseMatrixAction q C (integratedCardinalMatrix lam (higherBandTargetScale d n N μ) U) c Φ -
      η ^ 2 * (∏ i, p i) * ∑ i, (w i) ^ 2 * highResponseVarianceTerm a V η g w (fun i => highFrameFeature (U i)) c y i := by
    have hmat : integratedCardinalMatrix (D := D) lam (max 1 (higherBandTargetScale d n N μ)) U =
        integratedCardinalMatrix lam (higherBandTargetScale d n N μ) U := by
      funext γ δ; exact integrated_cardinal_matrix_max_one (by omega) lam hnuN U γ δ
    rw [highCardinalRawNumerator_eq_alias_defect ad bd lam haD hab hlam (le_max_left _ _) D D q (by omega) hnD hnD hnD C a V η hC U hU p g w hp c y,
      ← hmat, integrated_cardinal_response_heat hnD q C a V η lam (max 1 (higherBandTargetScale d n N μ)) hC (le_max_left _ _) U g w c y]
    simp only [mul_add, mul_sub, sub_mul, mul_one, Finset.sum_sub_distrib, Φ]; ring
  unfold completeSourceRawNumerator completeSourceSignedFirstAction
  rw [finePairThreeRowFirstAction, hu, hc, finePairFineFirstAction_alias_even_field ad bd ℓ N haD hab M q C U p hp c Φ,
    hsing, hfam, hcSum, hfSum, show (0 + 0 + (finePairPairAliasAction ad bd ℓ N M q C U p c Φ + finePairEvenFieldAction ad bd ℓ N M q C U p c Φ) + 0 +
      (coarseA n + (fineA n + ∑ j : Fin (D - 2), if j.val + 3 < n then fineA (j.val + 3) else 0))) =
      (coarseA n + fineA n) + (∑ j : Fin (D - 2), if j.val + 3 < n then fineA (j.val + 3) else 0) +
      finePairPairAliasAction ad bd ℓ N M q C U p c Φ + finePairEvenFieldAction ad bd ℓ N M q C U p c Φ by ring,
    hmatch, halias, hcard]
  by_cases hnM : M < n
  · simp only [ite_eq_left hnM, Φ]; ring
  · rw [ite_eq_right hnM, finePairPairAliasAction_zero_selected_count ad bd ℓ N haD hab M q hn (le_of_not_gt hnM) C U p c]
    simp only [ite_eq_right hnM, Φ]; ring

private def sourceRowSignedMeasure {d D M q : ℕ} [NeZero d] (a b C lam ℓ N μ : ℝ) :
    (i : SourceRowIndex d D M q a b C lam ℓ N μ) → SignedMeasure (SourceRowMark d D M q a b C lam ℓ N μ i)
  | .inl .unit => highPacketSignedMeasure (Measure.dirac ()) a b D 2 D q C (fun _ => finePairUnitMatrix d D)
  | .inl .coarse => highPacketSignedMeasure (finePairTimeFieldMeasure d 0 ℓ) a b D 2 D q C (finePairTimeMatrix d (finePairDistanceMatrix d D))
  | .inl .fine => finePairPacketSignedMeasure (finePairTimeFieldMeasure d ℓ N) a b M q C (finePairTimeMatrix d (finePairDistanceMatrix d D))
  | .inr (.inl _) => highPacketSignedMeasure (Measure.dirac ()) a b D 1 D q C (fun _ => finePairUnitMatrix d D)
  | .inr (.inr i) => higherBandSignedRow d (higherBandFamilyTarget i.val) (higherBandFamilyGuardDegree M i.val) D q a b C lam ℓ (higherBandFamilyUpper d ℓ N μ i.val) i.val.2

private theorem sourceRow_activated_signed_action {d k D M q : ℕ} [NeZero d] (a b C lam ℓ N μ : ℝ)
    (hpos : ∀ i, 0 < (sourceRowData d k D M q a b C lam ℓ N μ).rowMass i)
    (i : SourceRowIndex d D M q a b C lam ℓ N μ)
    (F : SourceRowMark d D M q a b C lam ℓ N μ i → ℝ) (hF : Measurable F) (L : ℝ) (hFbound : ∀ e, ‖F e‖ ≤ L) :
    (∫ e, (sourceRowData d k D M q a b C lam ℓ N μ).rowActivation i e * F e
      ∂(sourceRowData d k D M q a b C lam ℓ N μ).rowLaw i) =
      ∫ᵛ e, F e ∂<•sourceRowSignedMeasure a b C lam ℓ N μ i := by
  cases i with
  | inl p =>
    cases p
    · exact absoluteMarkLaw_signed_action ((Measure.dirac ()).prod Measure.count) _
        (highPacketMarkWeight_integrable (Measure.dirac ()) a b D 2 D q C (fun _ => finePairUnitMatrix d D) (fun _ _ => measurable_const) (integrable_const _))
        (highPacketMarkWeight_measurable a b D 2 D q C (fun _ => finePairUnitMatrix d D) (fun _ _ => measurable_const)) (hpos (.inl .unit)) F hF L hFbound
    · exact absoluteMarkLaw_signed_action ((finePairTimeFieldMeasure d 0 ℓ).prod Measure.count) _
        (highPacketMarkWeight_integrable _ a b D 2 D q C (finePairTimeMatrix d (finePairDistanceMatrix d D)) (finePairTimeMatrix_measurable d _) (finePairTimeMatrix_cost_integrable d 0 ℓ _))
        (highPacketMarkWeight_measurable a b D 2 D q C (finePairTimeMatrix d (finePairDistanceMatrix d D)) (finePairTimeMatrix_measurable d _)) (hpos (.inl .coarse)) F hF L hFbound
    · exact absoluteMarkLaw_signed_action ((finePairTimeFieldMeasure d ℓ N).prod Measure.count) _
        (finePairPacketWeight_integrable _ a b M q C (finePairTimeMatrix d (finePairDistanceMatrix d D)) (finePairTimeMatrix_measurable d _) (finePairTimeMatrix_cost_integrable d ℓ N _))
        (finePairPacketWeight_measurable a b M q C (finePairTimeMatrix d (finePairDistanceMatrix d D)) (finePairTimeMatrix_measurable d _)) (hpos (.inl .fine)) F hF L hFbound
  | inr i =>
    cases i with
    | inl _ =>
      exact absoluteMarkLaw_signed_action ((Measure.dirac ()).prod Measure.count) _
        (highPacketMarkWeight_integrable (Measure.dirac ()) a b D 1 D q C (fun _ => finePairUnitMatrix d D) (fun _ _ => measurable_const) (integrable_const _))
        (highPacketMarkWeight_measurable a b D 1 D q C (fun _ => finePairUnitMatrix d D) (fun _ _ => measurable_const)) (hpos (.inr (.inl ()))) F hF L hFbound
    | inr i =>
      letI := higherBandCarrierMeasure_finite d (higherBandFamilyTarget i.val) ℓ (higherBandFamilyUpper d ℓ N μ i.val) i.property.1 i.val.2
      exact absoluteMarkLaw_signed_action _ _
        (highPacketMarkWeight_integrable _ a b _ _ D q C _ (higherBandCarrierAmplitude_measurable d _ D lam i.val.2)
          (higherBandCarrierAmplitude_cost_integrable d _ D lam ℓ _ i.property.1 i.val.2))
        (highPacketMarkWeight_measurable a b _ _ D q C _ (higherBandCarrierAmplitude_measurable d _ D lam i.val.2))
        (hpos (.inr (.inr i))) F hF L hFbound

attribute [local irreducible] highUnionSourceDensity highUnionSourceState historyMarkedAppend in
private theorem completeSourceRawNumerator_eq_canonical
    {d k D M q n : ℕ} [NeZero d] [NeZero k] [LinearOrder (HighWindowLabels d k)]
    (C : ModelConstants d) (hD : 3 ≤ D) (hq : 1 ≤ q) (hM : highCenterResolutionThreshold C ≤ (M : ℝ))
    (Cfr lam ℓ N μ : ℝ) (hCfr : 1 ≤ Cfr) (hℓ : 0 < ℓ) (hℓN : ℓ < N)
    (j : HighWindowLabels d k) (h : HighCompleteSourceHistory C k D M q Cfr lam ℓ N μ)
    (x : Fin n → Covariate d) (hx : ∀ u, x u ∈ highTorusPatch d k j)
    (a V η : ℝ) (ha : a ≠ 0)
    (hp : ∀ v : HighFrameIndex d D → ℝ, (∑ γ, |v γ|) ≤ Cfr⁻¹ → ∀ u b,
      0 ≤ ternaryMass a (coefficientRegression η
        (fun u => highLocalFieldWithout d k D η (highUnionSourceState C (completeSourceRows C k D M q Cfr lam ℓ N μ) h).2 j (x u))
        (fun u => highPeriodicTensor d k j (x u)) (fun u : Fin n => highLocalFrameFeature (D := D) k j (x u)) v u) V b)
    (y : Fin n → Fin 3) :
    let R := completeSourceRows C k D M q Cfr lam ℓ N μ
    highUnionSourceRawNumerator C R n a V η h j x y =
      completeSourceRawNumerator (C.densityLower + 1 / (M : ℝ)) (C.densityUpper - 1 / (M : ℝ))
        lam ℓ N μ D M q Cfr a V η (fun u => highLocalCoordinates d k j (x u))
        (fun u => highUnionSourceDensity C R h (x u))
        (fun u => highLocalFieldWithout d k D η (highUnionSourceState C R h).2 j (x u))
        (fun u => highPeriodicTensor d k j (x u)) ((highUnionSourceState C R h).2 j) y := by
  dsimp only
  let ad := C.densityLower + 1 / (M : ℝ); let bd := C.densityUpper - 1 / (M : ℝ)
  let R := completeSourceRows C k D M q Cfr lam ℓ N μ
  let G := completeSourceRows_guards C k D M q hD hq hM Cfr lam ℓ N μ hCfr hℓ hℓN
  let c := (highUnionSourceState C R h).2 j
  let p := fun u : Fin n => highUnionSourceDensity C R h (x u)
  let g := fun u : Fin n => highLocalFieldWithout d k D η (highUnionSourceState C R h).2 j (x u)
  let w := fun u : Fin n => highPeriodicTensor d k j (x u)
  let U := fun u : Fin n => highLocalCoordinates d k j (x u)
  let Φ (v : HighFrameIndex d D → ℝ) := highResponseProduct a V η g w (fun u : Fin n => highLocalFrameFeature (D := D) k j (x u)) v y
  let O (e : HighUnionMark (SourceRowMark d D M q ad bd Cfr lam ℓ N μ)) :=
    (∏ u, highUnionSourceResetDensity C R j h e (x u)) * Φ (highUnionSourceResetCoefficient C R j h e)
  letI : StandardBorelSpace (HighUnionMark (SourceRowMark d D M q ad bd Cfr lam ℓ N μ)) := highUnionMark_standardBorel
  have hpos := completeSourceRows_mass_positive (k := k) C hD hq hM Cfr lam ℓ N μ hCfr hℓ hℓN
  have hc := highUnionSourceState_coefficient_ball C R G h j
  have hmΦ : Measurable Φ := highMarkedResponseProduct_measurable a V η (fun v => v) (fun γ => measurable_pi_apply γ) g w _ y
  have hmO : Measurable O := (Finset.measurable_fun_prod _ fun u _ =>
    (highUnionSourceResetDensity_measurable C R G j h).comp (measurable_id.prodMk measurable_const)).mul
    (hmΦ.comp (measurable_pi_iff.mpr (highUnionSourceResetCoefficient_measurable C R G j h)))
  have hOb (e) : ‖O e‖ ≤ C.densityUpper ^ n := by
    change |(∏ u, highUnionSourceResetDensity C R j h e (x u)) * Φ _| ≤ _; rw [abs_mul]
    exact (mul_le_mul (finite_density_product_abs_bound _ C.densityUpper (zero_lt_one.trans C.one_lt_densityUpper).le
        fun u => highUnionSourceResetDensity_abs_le C R G j h e (x u))
      (highMarkedResponseProduct_abs_le_one a V η ha g w _ _ (hp _ (highUnionResponseReset_ball R Cfr (by linarith) G.vector_ball G.time_interval e c hc)) y)
      (abs_nonneg _) (pow_nonneg (zero_lt_one.trans C.one_lt_densityUpper).le n)).trans_eq (mul_one _)
  have hO (i) (e : SourceRowMark d D M q ad bd Cfr lam ℓ N μ i) :
      O (Sum.inl ⟨i, e⟩) = (∏ u, (R.rowSlope j i e (x u) * p u + R.rowIntercept i e)) *
        Φ (coefficientReset c (R.rowVector i e) (R.rowTime i e)) := by
    have hreset (u) : highUnionSourceResetDensity C R j h (Sum.inl ⟨i, e⟩) (x u) = R.rowSlope j i e (x u) * p u + R.rowIntercept i e := by
      unfold highUnionSourceResetDensity highUnionSourceDensity; rw [highUnionSourceState_append]
      change (if x u ∈ highTorusPatch d k j then R.rowSlope j i e (x u) * _ + R.rowIntercept i e else _) = _
      rw [ite_eq_left (hx u)]; dsimp only [p]; unfold highUnionSourceDensity; rfl
    simp only [O, hreset, highUnionSourceResetCoefficient, highUnionResponseReset, highUnionResponseVector, highUnionResponseTime, Sum.elim_inl, c]
  have hact : highMarkedResponseAction (highUnionLaw R (highCenterMix C)) (highUnionActivation R (highCenterMix C)) a V η
      (fun e u => highUnionSourceResetDensity C R j h e (x u)) (highUnionSourceResetCoefficient C R j h) g w
      (fun u => highLocalFrameFeature (D := D) k j (x u)) y =
      completeSourceSignedFirstAction ad bd lam ℓ N μ D M q Cfr U p c Φ := by
    have hmul : highMarkedResponseAction (highUnionLaw R (highCenterMix C)) (highUnionActivation R (highCenterMix C)) a V η
        (fun e u => highUnionSourceResetDensity C R j h e (x u)) (highUnionSourceResetCoefficient C R j h) g w
        (fun u => highLocalFrameFeature (D := D) k j (x u)) y =
        ∫ e, highUnionActivation R (highCenterMix C) e * O e ∂highUnionLaw R (highCenterMix C) :=
      integral_congr_ae (Filter.Eventually.of_forall fun e => by dsimp only [O, Φ]; ring)
    rw [hmul, highUnionSource_bounded_action C R G hpos O hmO (C.densityUpper ^ n) hOb]
    have hsum : (∑ i, ∫ e, R.rowActivation i e * O (Sum.inl ⟨i, e⟩) ∂(R.rowLaw i)) =
        ∑ i : SourceRowIndex d D M q ad bd Cfr lam ℓ N μ,
          ∫ᵛ e, O (Sum.inl ⟨i, e⟩) ∂<•sourceRowSignedMeasure ad bd Cfr lam ℓ N μ i :=
      Finset.sum_congr rfl fun i _ => sourceRow_activated_signed_action ad bd Cfr lam ℓ N μ hpos i
        (fun e => O (Sum.inl ⟨i, e⟩)) (hmO.comp (measurable_inl.comp (rowSigmaMk_measurable i))) (C.densityUpper ^ n) fun _ => hOb _
    rw [hsum, Fintype.sum_sum_type, Fintype.sum_sum_type]
    have htags : (Finset.univ : Finset FinePairRowTag) = {.unit, .coarse, .fine} := by decide
    have hunit : (∫ᵛ e, O (Sum.inl ⟨Sum.inl .unit, e⟩) ∂<•sourceRowSignedMeasure ad bd Cfr lam ℓ N μ (Sum.inl .unit)) =
        finePairUnitFirstAction ad bd D q Cfr p c Φ := by
      unfold finePairUnitFirstAction sourceRowSignedMeasure; congr 1; funext e; rw [hO]; congr 1
      refine Finset.prod_congr rfl fun u _ => ?_
      simp only [R, completeSourceRows, sourceRowData, sourceRowComponent, highUnionRowRestrict, finePairRowData,
        finePairRowSlope, finePairRowIntercept, highPacketSlope, highPacketIntercept, highPacketObservable, localDensityReset]; ring
    have hcoarse : (∫ᵛ e, O (Sum.inl ⟨Sum.inl .coarse, e⟩) ∂<•sourceRowSignedMeasure ad bd Cfr lam ℓ N μ (Sum.inl .coarse)) =
        finePairCoarseFirstAction ad bd ℓ D q Cfr U p c Φ := by
      unfold finePairCoarseFirstAction sourceRowSignedMeasure; congr 1; funext e; rw [hO]; congr 1
      refine Finset.prod_congr rfl fun u _ => ?_
      simp only [R, completeSourceRows, sourceRowData, sourceRowComponent, highUnionRowRestrict, finePairRowData,
        finePairRowSlope, finePairRowIntercept, highPacketSlope, highPacketIntercept, highPacketObservable, localDensityReset, U]; ring
    have hfine : (∫ᵛ e, O (Sum.inl ⟨Sum.inl .fine, e⟩) ∂<•sourceRowSignedMeasure ad bd Cfr lam ℓ N μ (Sum.inl .fine)) =
        finePairFineFirstAction ad bd ℓ N M q Cfr U p c Φ := by
      unfold finePairFineFirstAction sourceRowSignedMeasure; congr 1; funext e; rw [hO]; congr 1
      refine Finset.prod_congr rfl fun u _ => ?_
      simp only [R, completeSourceRows, sourceRowData, sourceRowComponent, highUnionRowRestrict, finePairRowData,
        finePairRowSlope, finePairRowIntercept, finePairPacketSlope, finePairPacketIntercept, finePairPacketObservable, finePairDensityReset, U]; ring
    have hsingle : (∫ᵛ e, O (Sum.inl ⟨Sum.inr (Sum.inl ()), e⟩) ∂<•sourceRowSignedMeasure ad bd Cfr lam ℓ N μ (Sum.inr (Sum.inl ()))) =
        singletonFirstAction ad bd D q Cfr p c Φ := by
      unfold singletonFirstAction sourceRowSignedMeasure; congr 1; funext e; rw [hO]; congr 1
      refine Finset.prod_congr rfl fun u _ => ?_
      simp only [R, completeSourceRows, sourceRowData, sourceRowComponent, singletonRowData,
        highPacketSlope, highPacketIntercept, highPacketObservable, localDensityReset]; ring
    have hhigher (i : HigherBandFamilyIndex d D M q ad bd Cfr lam ℓ N μ) :
        (∫ᵛ e, O (Sum.inl ⟨Sum.inr (Sum.inr i), e⟩) ∂<•sourceRowSignedMeasure ad bd Cfr lam ℓ N μ (Sum.inr (Sum.inr i))) =
        higherBandFirstAction ad bd lam ℓ (higherBandFamilyUpper d ℓ N μ i.val) (higherBandFamilyTarget i.val)
          (higherBandFamilyGuardDegree M i.val) D q Cfr i.val.2 U p c Φ := by
      unfold higherBandFirstAction sourceRowSignedMeasure; congr 1; funext e; rw [hO]; congr 1
      refine Finset.prod_congr rfl fun u _ => ?_
      simp only [R, completeSourceRows, sourceRowData, sourceRowComponent, higherBandFamilyComponent,
        higherBandRowData, highPacketSlope, highPacketIntercept, highPacketObservable, localDensityReset, U]; ring
    simp only [htags]; simp [hunit, hcoarse, hfine, hsingle, hhigher, Fintype.sum_unique,
      completeSourceSignedFirstAction, finePairThreeRowFirstAction, add_assoc]
  unfold highUnionSourceRawNumerator highMarkedSampleNumerator completeSourceRawNumerator
  dsimp only [R, ad, bd, c, p, g, w, U, Φ] at hact
  change highMarkedResponseAction (highUnionLaw (completeSourceRows C k D M q Cfr lam ℓ N μ) (highCenterMix C))
      (highUnionActivation (completeSourceRows C k D M q Cfr lam ℓ N μ) (highCenterMix C)) a V η
      (fun e u => highUnionSourceResetDensity C (completeSourceRows C k D M q Cfr lam ℓ N μ) j h e (x u))
      (highUnionSourceResetCoefficient C (completeSourceRows C k D M q Cfr lam ℓ N μ) j h)
      (fun u => highLocalFieldWithout d k D η (highUnionSourceState C (completeSourceRows C k D M q Cfr lam ℓ N μ) h).2 j (x u))
      (fun u => highPeriodicTensor d k j (x u)) (fun u => highLocalFrameFeature k j (x u)) y - _ = _
  rw [hact]; rfl

set_option backward.isDefEq.respectTransparency true in
attribute [local irreducible] highUnionSourceDensity highUnionSourceState historyMarkedAppend in
private theorem completeSourceNumerator_all_count_bound
    {d k D M q n : ℕ} [NeZero d] [NeZero k] [LinearOrder (HighWindowLabels d k)]
    (C : ModelConstants d) (hD : 3 ≤ D) (hq : 1 ≤ q) (hM : highCenterResolutionThreshold C ≤ (M : ℝ))
    (Cfr lam ℓ N μ : ℝ) (hCfr : 1 ≤ Cfr) (hℓ : 0 < ℓ) (hℓN : ℓ < N) (hn : 1 ≤ n)
    (j : HighWindowLabels d k) (h : HighCompleteSourceHistory C k D M q Cfr lam ℓ N μ)
    (a V η ρ : ℝ) (ha : 0 < a) (hη : 0 ≤ η) (hρ : 0 ≤ ρ) (hηρ : η ≤ ρ / 2)
    (x : Fin n → Covariate d) (g w : Fin n → ℝ) (φ : Fin n → HighFrameIndex d D → ℝ)
    (hg : ∀ u, |g u| ≤ ρ / 2) (hw : ∀ u, |w u| ≤ 1)
    (hφ : ∀ v : HighFrameIndex d D → ℝ, (∑ γ, |v γ|) ≤ Cfr⁻¹ → ∀ u, |∑ γ, φ u γ * v γ| ≤ 1)
    (hp : ∀ f : ℝ, |f| ≤ ρ → ∀ y, 0 ≤ ternaryMass a f V y) (y : Fin n → Fin 3) :
    let R := completeSourceRows C k D M q Cfr lam ℓ N μ
    |highMarkedResponseAction (highUnionLaw R (highCenterMix C)) (highUnionActivation R (highCenterMix C)) a V η
      (fun e u => highUnionSourceResetDensity C R j h e (x u)) (highUnionSourceResetCoefficient C R j h) g w φ y -
      η ^ 2 * (∏ u, highUnionSourceDensity C R h (x u)) *
        ∑ u, (w u) ^ 2 * highResponseVarianceTerm a V η g w φ ((highUnionSourceState C R h).2 j) y u| ≤
      (highSeparatedScoreExponentialConstant a ρ C.densityUpper 1 1) ^ n * η ^ 2 * (highRowTotalMass R.rowMass + 1) := by
  dsimp only
  let ad := C.densityLower + 1 / (M : ℝ); let bd := C.densityUpper - 1 / (M : ℝ)
  let R := completeSourceRows C k D M q Cfr lam ℓ N μ
  let G := completeSourceRows_guards C k D M q hD hq hM Cfr lam ℓ N μ hCfr hℓ hℓN
  have hCf : 0 < Cfr := by linarith
  have hpos := completeSourceRows_mass_positive (k := k) C hD hq hM Cfr lam ℓ N μ hCfr hℓ hℓN
  letI : StandardBorelSpace (HighUnionMark (SourceRowMark d D M q ad bd Cfr lam ℓ N μ)) := highUnionMark_standardBorel
  let c := (highUnionSourceState C R h).2 j
  have hc : ∑ γ, |c γ| ≤ Cfr⁻¹ := highUnionSourceState_coefficient_ball C R G h j
  have hball_mass (v : HighFrameIndex d D → ℝ) (hv : ∑ γ, |v γ| ≤ Cfr⁻¹) (u : Fin n) (b : Fin 3) :
      0 ≤ ternaryMass a (coefficientRegression η g w φ v u) V b := by
    apply hp; change |g u + η * w u * ∑ γ, φ u γ * v γ| ≤ ρ
    have hh : |η * w u * ∑ γ, φ u γ * v γ| ≤ η := by
      rw [abs_mul, abs_mul, abs_of_nonneg hη]
      have ht := mul_le_mul (hw u) (hφ v hv u) (abs_nonneg _) zero_le_one
      nlinarith [mul_le_mul_of_nonneg_left ht hη]
    exact (abs_add_le _ _).trans (by linarith [hg u])
  let β₀ : HighFrameIndex d D := ⟨fun _ => 0, by simp⟩
  let r₀ : HighResponseMarkIndex (HighFrameIndex d D) q := ((β₀, β₀), (false, false), 0)
  let reset (i : SourceRowIndex d D M q ad bd Cfr lam ℓ N μ) (z : SourceRowDensityMark d D M q ad bd Cfr lam ℓ N μ i) (u : Fin n) : ℝ :=
    highUnionSourceResetDensity C R j h (Sum.inl ⟨i, sourceRowDensityLift d D M q ad bd Cfr lam ℓ N μ r₀ i z⟩) (x u)
  have hresetMeas (i) (u) : Measurable (fun z => reset i z u) :=
    (highUnionSourceResetDensity_measurable C R G j h).comp
      ((measurable_inl.comp ((rowSigmaMk_measurable i).comp (sourceRowDensityLift_measurable d D M q ad bd Cfr lam ℓ N μ r₀ i))).prodMk measurable_const)
  have hirrel (i) (e : SourceRowMark d D M q ad bd Cfr lam ℓ N μ i) (u) :
      highUnionSourceResetDensity C R j h (Sum.inl ⟨i, e⟩) (x u) = reset i (sourceRowDensityProj d D M q ad bd Cfr lam ℓ N μ i e) u := by
    dsimp only [reset]; unfold highUnionSourceResetDensity highUnionSourceDensity
    change (highUnionSourceState C R _).1 (x u) = (highUnionSourceState C R _).1 (x u)
    rw [highUnionSourceState_append, highUnionSourceState_append]
    change (if x u ∈ highTorusPatch d k j then R.rowSlope j i e (x u) * _ + R.rowIntercept i e else _) =
      (if x u ∈ highTorusPatch d k j then R.rowSlope j i (sourceRowDensityLift d D M q ad bd Cfr lam ℓ N μ r₀ i
        (sourceRowDensityProj d D M q ad bd Cfr lam ℓ N μ i e)) (x u) * _ +
        R.rowIntercept i (sourceRowDensityLift d D M q ad bd Cfr lam ℓ N μ r₀ i (sourceRowDensityProj d D M q ad bd Cfr lam ℓ N μ i e)) else _)
    simp only [R, completeSourceRows]
    rw [sourceRow_density_projection_slope d k D M q ad bd Cfr lam ℓ N μ r₀ j i e (x u),
      sourceRow_density_projection_intercept d k D M q ad bd Cfr lam ℓ N μ r₀ i e]
  let O (e : HighUnionMark (SourceRowMark d D M q ad bd Cfr lam ℓ N μ)) :=
    (∏ u, highUnionSourceResetDensity C R j h e (x u)) * highResponseProduct a V η g w φ (highUnionSourceResetCoefficient C R j h e) y
  have hmO : Measurable O := (Finset.measurable_fun_prod _ fun u _ =>
    (highUnionSourceResetDensity_measurable C R G j h).comp (measurable_id.prodMk measurable_const)).mul
    (highMarkedResponseProduct_measurable a V η _ (highUnionSourceResetCoefficient_measurable C R G j h) g w φ y)
  have hOb (e) : ‖O e‖ ≤ C.densityUpper ^ n := by
    change |(∏ u, highUnionSourceResetDensity C R j h e (x u)) * highResponseProduct a V η g w φ _ y| ≤ _; rw [abs_mul]
    exact (mul_le_mul (finite_density_product_abs_bound _ C.densityUpper (zero_lt_one.trans C.one_lt_densityUpper).le
        fun u => highUnionSourceResetDensity_abs_le C R G j h e (x u))
      (highMarkedResponseProduct_abs_le_one a V η ha.ne' g w φ _ (hball_mass _ (highUnionResponseReset_ball R Cfr hCf G.vector_ball G.time_interval e c hc)) y)
      (abs_nonneg _) (pow_nonneg (zero_lt_one.trans C.one_lt_densityUpper).le _)).trans_eq (mul_one _)
  have hact_eq : highMarkedResponseAction (highUnionLaw R (highCenterMix C)) (highUnionActivation R (highCenterMix C)) a V η
      (fun e u => highUnionSourceResetDensity C R j h e (x u)) (highUnionSourceResetCoefficient C R j h) g w φ y =
      ∑ i, highMarkedResponseAction (R.rowLaw i) (R.rowActivation i) a V η
        (fun e => reset i (sourceRowDensityProj d D M q ad bd Cfr lam ℓ N μ i e))
        (fun e => coefficientReset c (R.rowVector i e) (R.rowTime i e)) g w φ y := by
    unfold highMarkedResponseAction; simp_rw [mul_assoc]
    rw [highUnionSource_bounded_action C R G hpos O hmO (C.densityUpper ^ n) hOb]
    refine Finset.sum_congr rfl fun i _ => integral_congr_ae (Filter.Eventually.of_forall fun e => by
      simp only [O, hirrel, highUnionSourceResetCoefficient, highUnionResponseReset, highUnionResponseVector, highUnionResponseTime, Sum.elim_inl, c])
  have hrow (i : SourceRowIndex d D M q ad bd Cfr lam ℓ N μ) :
      |highMarkedResponseAction (R.rowLaw i) (R.rowActivation i) a V η
        (fun e => reset i (sourceRowDensityProj d D M q ad bd Cfr lam ℓ N μ i e))
        (fun e => coefficientReset c (R.rowVector i e) (R.rowTime i e)) g w φ y| ≤
      (C.densityUpper ^ n * highSeparatedDerivativeBudget a ρ * (n : ℝ) ^ 2 * η ^ 2) * R.rowMass i := by
    have hdu := (zero_lt_one.trans C.one_lt_densityUpper).le
    have hrb := fun e u => highUnionSourceResetDensity_abs_le C R G j h (Sum.inl ⟨i, sourceRowDensityLift d D M q ad bd Cfr lam ℓ N μ r₀ i e⟩) (x u)
    cases i with
    | inl p =>
      cases p
      · exact responseTensor_reference_all_count_bound (Measure.dirac ()) q hn Cfr a V η ρ C.densityUpper hCf ha hη hρ hηρ hdu
          (densityPacketWeight ad bd D 2 D) (fun _ => finePairUnitMatrix d D)
          (highPacketMarkWeight_measurable ad bd D 2 D q Cfr (fun _ => finePairUnitMatrix d D) fun _ _ => measurable_const)
          (highPacketMarkWeight_integrable (Measure.dirac ()) ad bd D 2 D q Cfr (fun _ => finePairUnitMatrix d D) (fun _ _ => measurable_const) (integrable_const _))
          (hpos (.inl .unit)) (fun ζ e => reset (.inl .unit) (ζ, e))
          (fun e u => (hresetMeas (.inl .unit) u).comp (measurable_id.prodMk measurable_const))
          (fun ζ e u => hrb (ζ, e) u) g w φ c hc hg hw hφ hp y
      · exact responseTensor_reference_all_count_bound (finePairTimeFieldMeasure d 0 ℓ) q hn Cfr a V η ρ C.densityUpper hCf ha hη hρ hηρ hdu
          (densityPacketWeight ad bd D 2 D) (finePairTimeMatrix d (finePairDistanceMatrix d D))
          (highPacketMarkWeight_measurable ad bd D 2 D q Cfr _ (finePairTimeMatrix_measurable d _))
          (highPacketMarkWeight_integrable _ ad bd D 2 D q Cfr _ (finePairTimeMatrix_measurable d _) (finePairTimeMatrix_cost_integrable d 0 ℓ _))
          (hpos (.inl .coarse)) (fun ζ e => reset (.inl .coarse) (ζ, e))
          (fun e u => (hresetMeas (.inl .coarse) u).comp (measurable_id.prodMk measurable_const))
          (fun ζ e u => hrb (ζ, e) u) g w φ c hc hg hw hφ hp y
      · exact responseTensor_reference_all_count_bound (finePairTimeFieldMeasure d ℓ N) q hn Cfr a V η ρ C.densityUpper hCf ha hη hρ hηρ hdu
          (finePairDensityWeight ad bd M) (finePairTimeMatrix d (finePairDistanceMatrix d D))
          (finePairPacketWeight_measurable ad bd M q Cfr _ (finePairTimeMatrix_measurable d _))
          (finePairPacketWeight_integrable _ ad bd M q Cfr _ (finePairTimeMatrix_measurable d _) (finePairTimeMatrix_cost_integrable d ℓ N _))
          (hpos (.inl .fine)) (fun ζ e => reset (.inl .fine) (ζ, e))
          (fun e u => (hresetMeas (.inl .fine) u).comp (measurable_id.prodMk measurable_const))
          (fun ζ e u => hrb (ζ, e) u) g w φ c hc hg hw hφ hp y
    | inr i =>
      cases i with
      | inl _ =>
        exact responseTensor_reference_all_count_bound (Measure.dirac ()) q hn Cfr a V η ρ C.densityUpper hCf ha hη hρ hηρ hdu
          (densityPacketWeight ad bd D 1 D) (fun _ => finePairUnitMatrix d D)
          (highPacketMarkWeight_measurable ad bd D 1 D q Cfr (fun _ => finePairUnitMatrix d D) fun _ _ => measurable_const)
          (highPacketMarkWeight_integrable (Measure.dirac ()) ad bd D 1 D q Cfr (fun _ => finePairUnitMatrix d D) (fun _ _ => measurable_const) (integrable_const _))
          (hpos (.inr (.inl ()))) (fun ζ e => reset (.inr (.inl ())) (ζ, e))
          (fun e u => (hresetMeas (.inr (.inl ())) u).comp (measurable_id.prodMk measurable_const))
          (fun ζ e u => hrb (ζ, e) u) g w φ c hc hg hw hφ hp y
      | inr i =>
        letI := higherBandCarrierMeasure_finite d (higherBandFamilyTarget i.val) ℓ (higherBandFamilyUpper d ℓ N μ i.val) i.property.1 i.val.2
        exact responseTensor_reference_all_count_bound (higherBandCarrierMeasure d _ ℓ _ i.val.2) q hn Cfr a V η ρ C.densityUpper hCf ha hη hρ hηρ hdu
          (densityPacketWeight ad bd (higherBandFamilyGuardDegree M i.val) (higherBandFamilyTarget i.val) D)
          (higherBandCarrierAmplitude d _ D lam i.val.2)
          (highPacketMarkWeight_measurable ad bd _ _ D q Cfr _ (higherBandCarrierAmplitude_measurable d _ D lam i.val.2))
          (highPacketMarkWeight_integrable _ ad bd _ _ D q Cfr _ (higherBandCarrierAmplitude_measurable d _ D lam i.val.2)
            (higherBandCarrierAmplitude_cost_integrable d _ D lam ℓ _ i.property.1 i.val.2))
          (hpos (.inr (.inr i))) (fun ζ e => reset (.inr (.inr i)) (ζ, e))
          (fun e u => (hresetMeas (.inr (.inr i)) u).comp (measurable_id.prodMk measurable_const))
          (fun ζ e u => hrb (ζ, e) u) g w φ c hc hg hw hφ hp y
  have haction : |highMarkedResponseAction (highUnionLaw R (highCenterMix C)) (highUnionActivation R (highCenterMix C)) a V η
      (fun e u => highUnionSourceResetDensity C R j h e (x u)) (highUnionSourceResetCoefficient C R j h) g w φ y| ≤
      (C.densityUpper ^ n * highSeparatedDerivativeBudget a ρ * (n : ℝ) ^ 2 * η ^ 2) * highRowTotalMass R.rowMass := by
    rw [hact_eq]
    exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ => hrow i).trans_eq (Finset.mul_sum _ _ _).symm)
  have hcorrection := high_response_variance_correction_abs_bound hn a V η C.densityUpper ha
    (zero_lt_one.trans C.one_lt_densityUpper).le (fun u => highUnionSourceDensity C R h (x u)) g w φ c hw
    (fun u => by have hi := highUnionSourceDensity_coarse_interval C R G h (x u); rw [abs_of_nonneg (C.densityLower_pos.le.trans hi.1)]; exact hi.2)
    (hball_mass c hc) y
  have hraw : |highMarkedResponseAction (highUnionLaw R (highCenterMix C)) (highUnionActivation R (highCenterMix C)) a V η
      (fun e u => highUnionSourceResetDensity C R j h e (x u)) (highUnionSourceResetCoefficient C R j h) g w φ y -
      η ^ 2 * (∏ u, highUnionSourceDensity C R h (x u)) * ∑ u, (w u) ^ 2 * highResponseVarianceTerm a V η g w φ c y u| ≤
      C.densityUpper ^ n * (highSeparatedDerivativeBudget a ρ * highRowTotalMass R.rowMass + 1 / a ^ 2) * (n : ℝ) ^ 2 * η ^ 2 :=
    (abs_sub _ _).trans ((add_le_add haction hcorrection).trans_eq (by ring))
  refine hraw.trans ?_
  simpa only [mul_one, div_one] using
    highSeparated_score_budget_absorb n hn a ρ C.densityUpper 1 1 η (highRowTotalMass R.rowMass)
      (zero_lt_one.trans C.one_lt_densityUpper).le zero_lt_one zero_lt_one G.total_positive.le

attribute [local irreducible] highUnionSourceDensity highUnionSourceState historyMarkedAppend in
theorem completeSource_original_all_geometry {d : ℕ} [NeZero d]
    (C : ModelConstants d) (Q : LowSmoothnessTernaryConstants C) :
    ∃ Cfr0 eta0 : ℝ, 1 ≤ Cfr0 ∧ 0 < eta0 ∧
      ∀ k D M q : ℕ, ∀ (_ : NeZero k), ∀ (_ : LinearOrder (HighWindowLabels d k)),
      4 ≤ k → 3 ≤ D → 2 ≤ q → highCenterResolutionThreshold C ≤ (M : ℝ) →
      ∀ Cfr c0 ell N mu cf : ℝ, Cfr0 ≤ Cfr → 1 ≤ ell → ell < N → 0 ≤ cf →
      cf * (k : ℝ) ^ (-C.smoothness) ≤ eta0 →
      shrunkDensityExponent C.densityLower C.densityUpper M ≤ c0 →
      (∀ j : Fin (D - 2), 0 < higherBandTargetScale d (j.val + 3) N mu) →
      (∀ j : Fin (D - 2), ell < higherBandTargetScale d (j.val + 3) N mu → j.val + 3 ≤ M) →
      ∀ Rbound : ℕ, (∀ r ∈ ordinaryFineAliasTargetSet d D ell N mu, 1 ≤ r ∧ r ≤ Rbound) →
      ∀ V : ℝ, |V - Q.v| ≤ Q.ρ → ∀ j : HighWindowLabels d k,
      ∀ h : HighCompleteSourceHistory C k D M q Cfr (spatialInterpolationLambda d) ell N mu,
      ∀ n : ℕ, ∀ x : Fin n → Covariate d, (∀ i, x i ∈ highTorusPatch d k j) →
      let R := completeSourceRows C k D M q Cfr (spatialInterpolationLambda d) ell N mu
      let eta := cf * (k : ℝ) ^ (-C.smoothness)
      let Chi := highSeparatedScoreExponentialConstant Q.a Q.ρ C.densityUpper 1 1
      selectedRawSquareEnergy (highUnionSourceRawNumerator C R n Q.a V eta h j) x ≤
        completeSourceGeometryEnvelope D M Rbound q C.densityLower C.densityUpper c0 ell N mu Cfr Q.a Q.ρ eta
          Chi (highRowTotalMass R.rowMass) n (highPatchProductChart d k j x) := by
  obtain ⟨Cfr0, hfr0, hfield⟩ := highFrameField_original_model_bounds C
  let eta0 := Q.ρ / (2 * ((2 : ℝ) ^ d + 1))
  refine ⟨Cfr0, eta0, hfr0, div_pos Q.ρ_pos (by positivity), ?_⟩
  intro k D M q hk0 horder hk hD hq hM Cfr c0 ell N mu cf hfr hell hellN hcf heta htau hnu hFine
    Rbound hI V hV j h n x hx
  letI := hk0; letI := horder
  let lam := spatialInterpolationLambda d
  let R := completeSourceRows C k D M q Cfr lam ell N mu
  let eta := cf * (k : ℝ) ^ (-C.smoothness)
  let c := (highUnionSourceState C R h).2
  let U := highPatchProductChart d k j x
  let p (i : Fin n) := highUnionSourceDensity C R h (x i)
  let g (i : Fin n) := highLocalFieldWithout d k D eta c j (x i)
  let w (i : Fin n) := highPeriodicTensor d k j (x i)
  let Chi := highSeparatedScoreExponentialConstant Q.a Q.ρ C.densityUpper 1 1
  have hellp : 0 < ell := zero_lt_one.trans_le hell
  have hfr1 : 1 ≤ Cfr := hfr0.trans hfr
  have hq1 : 1 ≤ q := by omega
  have G := completeSourceRows_guards C k D M q hD hq1 hM Cfr lam ell N mu hfr1 hellp hellN
  obtain ⟨had, hab⟩ := high_source_interval_numeric C (M : ℝ) hM
  have hen : 0 ≤ eta := by dsimp [eta]; positivity
  have hamp : ((2 : ℝ) ^ d + 1) * eta ≤ Q.ρ / 2 := by
    have ht := (le_div_iff₀ (by positivity : 0 < 2 * ((2 : ℝ) ^ d + 1))).mp heta; nlinarith
  have hehalf : eta ≤ Q.ρ / 2 := by nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) d]
  have hF := (hfield k hk0 hk cf hcf (fun l => highFramePolynomial (c l)) fun l =>
    (highFramePolynomial_coefficientL1_le _).trans ((highUnionSourceState_coefficient_ball C R G h l).trans
      ((inv_le_inv₀ (by linarith : 0 < Cfr) (by linarith : 0 < Cfr0)).mpr hfr))).1
  have hw (z : Covariate d) : |highPeriodicTensor d k j z| ≤ 1 := by
    rw [abs_of_nonneg (highPeriodicTensor_nonneg d k j z)]; exact highPeriodicTensor_le_one d k (by omega) j z
  have hprof (v : HighFrameIndex d D → ℝ) (hv : ∑ γ, |v γ| ≤ Cfr⁻¹) (z : Covariate d) :
      |∑ γ, highLocalFrameFeature k j z γ * v γ| ≤ 1 := highLocalFrameFeature_ball_abs_le_one k j z Cfr hfr1 v hv
  have hterm (v : HighFrameIndex d D → ℝ) (hv : ∑ γ, |v γ| ≤ Cfr⁻¹) (z : Covariate d) :
      |eta * highPeriodicTensor d k j z * ∑ γ, highLocalFrameFeature k j z γ * v γ| ≤ eta := by
    rw [abs_mul, abs_mul, abs_of_nonneg hen]
    have ht := mul_le_mul (hw z) (hprof v hv z) (abs_nonneg _) zero_le_one
    nlinarith [mul_le_mul_of_nonneg_left ht hen]
  have hg (z : Covariate d) : |highLocalFieldWithout d k D eta c j z| ≤ Q.ρ / 2 := by
    have hd := highFrameField_local_decomposition d k D hk eta c j z
    rw [show highLocalFieldWithout d k D eta c j z = highFrameField d k eta (fun l => highFramePolynomial (c l)) z -
        eta * highPeriodicTensor d k j z * ∑ γ, highLocalFrameFeature k j z γ * c j γ by linarith]
    exact (abs_sub _ _).trans ((add_le_add (hF z) (hterm (c j) (highUnionSourceState_coefficient_ball C R G h j) z)).trans (by nlinarith only [hamp]))
  have hreg (v : HighFrameIndex d D → ℝ) (hv : ∑ γ, |v γ| ≤ Cfr⁻¹) (z : Covariate d) :
      |highLocalFieldWithout d k D eta c j z + eta * highPeriodicTensor d k j z * ∑ γ, highLocalFrameFeature k j z γ * v γ| ≤ Q.ρ :=
    (abs_add_le _ _).trans (by linarith only [hg z, hterm v hv z, hehalf])
  have hp_mass (f : ℝ) (hf : |f| ≤ Q.ρ) (u : Fin 3) : 0 ≤ ternaryMass Q.a f V u := Q.c_pos.le.trans ((Q.legal f V hf hV).2.2.1 u)
  have hcanon (y : Fin n → Fin 3) : highUnionSourceRawNumerator C R n Q.a V eta h j x y =
      completeSourceRawNumerator (C.densityLower + 1 / (M : ℝ)) (C.densityUpper - 1 / (M : ℝ))
        lam ell N mu D M q Cfr Q.a V eta U p g w (c j) y :=
    completeSourceRawNumerator_eq_canonical C hD hq1 hM Cfr lam ell N mu hfr1 hellp hellN j h x hx
      Q.a V eta Q.a_pos.ne' (fun v hv i b => hp_mass _ (hreg v hv (x i)) b) y
  have hpi (i : Fin n) : p i ∈ Icc (C.densityLower + 1 / (M : ℝ)) (C.densityUpper - 1 / (M : ℝ)) :=
    highUnionSourceDensity_interval C R G h (x i)
  have hUi (i : Fin n) (r : Fin d) : |U i r| ≤ 2 := (highLocalCoordinates_abs_le_one d k j (x i) r).trans (by norm_num)
  have hfam_zero (hn2 : n ≤ 2) (Φ : (HighFrameIndex d D → ℝ) → ℝ) :
      (∑ i : HigherBandFamilyIndex d D M q (C.densityLower + 1 / (M : ℝ)) (C.densityUpper - 1 / (M : ℝ)) Cfr lam ell N mu,
        higherBandFirstAction (C.densityLower + 1 / (M : ℝ)) (C.densityUpper - 1 / (M : ℝ)) lam ell
          (higherBandFamilyUpper d ell N mu i.val) (higherBandFamilyTarget i.val)
          (higherBandFamilyGuardDegree M i.val) D q Cfr i.val.2 U p (c j) Φ) = 0 :=
    Finset.sum_eq_zero fun i _ => by
      have hr := (higherBandFamily_target_bounds d D M q _ _ Cfr lam ell N mu i).1
      rw [higherBandFirstAction_count_expansion _ _ lam ell _ had hab i.property.1 _ _ D q (by omega) (by omega) (by omega) Cfr i.val.2 U hUi p hpi (c j) Φ,
        Finset.powersetCard_eq_empty.mpr (by simpa using (show n < higherBandFamilyTarget i.val by omega)), Finset.sum_empty, mul_zero]
  change selectedRawSquareEnergy (highUnionSourceRawNumerator C R n Q.a V eta h j) x ≤
    completeSourceGeometryEnvelope D M Rbound q C.densityLower C.densityUpper c0 ell N mu Cfr Q.a Q.ρ eta
      Chi (highRowTotalMass R.rowMass) n U
  rcases n with _ | _ | _ | n
  · refine le_of_eq (Finset.sum_eq_zero fun y _ => ?_)
    rw [hcanon y]; unfold completeSourceRawNumerator completeSourceSignedFirstAction
    rw [finePairThreeRowFirstAction_small_count (by omega) _ _ ell N had hab D M q (by omega) Cfr U p hpi (c j),
      singletonFirstAction_zero_other_count _ _ had hab D q (by omega) (by omega) (by omega) Cfr p hpi (c j), hfam_zero (by omega)]
    simp
  · refine le_of_eq (Finset.sum_eq_zero fun y _ => ?_)
    rw [hcanon y]; unfold completeSourceRawNumerator completeSourceSignedFirstAction
    rw [finePairThreeRowFirstAction_small_count (by omega) _ _ ell N had hab D M q (by omega) Cfr U p hpi (c j),
      hfam_zero (by omega)]
    have hsing : singletonFirstAction (C.densityLower + 1 / (M : ℝ)) (C.densityUpper - 1 / (M : ℝ)) D q Cfr p (c j)
        (fun v => highResponseProduct Q.a V eta g w (fun i => highFrameFeature (U i)) v y) =
        eta ^ 2 * (∏ i, p i) * ∑ i, (w i) ^ 2 * highResponseVarianceTerm Q.a V eta g w (fun i => highFrameFeature (U i)) (c j) y i := by
      rw [singletonFirstAction_eq_packet _ _ had hab D q Cfr p hpi (c j)]; unfold highSeparatedPacketAction
      simp_rw [densityPacketAction_mul_right]
      have hh := density_packet_product_count_selector (Finset.univ : Finset (Fin 1)) _ _ had hab D 1 D (by norm_num) (by omega) (by simpa using (show 1 ≤ D by omega)) (by simpa using (show 1 ≤ D by omega)) p (fun _ _ => 1)
      have hpow : (Finset.univ : Finset (Fin 1)).powersetCard 1 = {Finset.univ} := by simpa using Finset.powersetCard_self (Finset.univ : Finset (Fin 1))
      have hsym1 : densitySeparatedSym 1 (fun _ _ => (1 : ℝ)) (Finset.univ : Finset (Fin 1)) = 1 := by
        let e : Fin 1 ≃ (Finset.univ : Finset (Fin 1)) := ((Fintype.equivFin _).trans (finCongr (by simp))).symm
        rw [densitySeparatedSym_eq_permutation_average 1 _ _ e]; simp
      simp only [Finset.card_univ, Fintype.card_fin, ite_true, hpow, Finset.sum_singleton, hsym1, mul_one] at hh
      simp_rw [hh]; simp only [integral_dirac]
      have he := high_response_matrix_heat q hq1 Cfr Q.a V eta (finePairUnitMatrix d D) (by linarith)
        (finePairUnitMatrix_symmetric d D) g w (fun i => highFrameFeature (U i)) (c j) y (fun _ => 1)
        fun i l => by have : i = l := Subsingleton.elim _ _; simp [finePairUnitMatrix_kernel, this]
      rw [he]; simp only [mul_one]; ring
    rw [hsing]; ring
  · have hM2 : 2 ≤ M := by exact_mod_cast (highCenterResolution_guards C (M : ℝ) hM).1
    have hQi (i : Fin 2) : U i ∈ hyperplaneCube d := highLocalCoordinates_abs_le_one d k j (x i)
    have he (y : Fin 2 → Fin 3) : highUnionSourceRawNumerator C R 2 Q.a V eta h j x y =
        finePairCountTwoRawNumerator (C.densityLower + 1 / (M : ℝ)) (C.densityUpper - 1 / (M : ℝ)) ell N D M q Cfr Q.a V eta U p g w (c j) y := by
      rw [hcanon y]; unfold completeSourceRawNumerator completeSourceSignedFirstAction
      rw [singletonFirstAction_zero_other_count _ _ had hab D q (by omega) (by omega) (by omega) Cfr p hpi (c j), hfam_zero (by omega)]
      simp only [add_zero]; unfold finePairCountTwoRawNumerator
      rw [show (∏ i : Fin (0 + 1 + 1), p i) = p 0 * p 1 from Fin.prod_univ_two p]
    have hhs : selectedRawSquareEnergy (highUnionSourceRawNumerator C R 2 Q.a V eta h j) x =
        ∑ y : Fin 2 → Fin 3, finePairCountTwoRawNumerator (C.densityLower + 1 / (M : ℝ)) (C.densityUpper - 1 / (M : ℝ)) ell N D M q Cfr Q.a V eta U p g w (c j) y ^ 2 :=
      Finset.sum_congr (by ext y; simp) fun y _ => congrArg (· ^ 2) (he y)
    have hcap := finePairCountTwoRawNumerator_sum_square_le_geometry hD _ _ ell N had hab hellp.le hellN.le D M q (by omega) hM2 hq
      Cfr Q.a V eta Q.ρ (by linarith) Q.a_pos Q.ρ_pos.le U hQi p g w hpi (fun i => hw (x i)) (c j)
      (fun i => hreg (c j) (highUnionSourceState_coefficient_ball C R G h j) (x i))
    simp only [one_div] at hhs hcap ⊢
    exact hhs.trans_le hcap
  · by_cases hnD : n + 3 ≤ D
    · simp only [completeSourceGeometryEnvelope, ite_eq_left hnD]
      have hhs : selectedRawSquareEnergy (highUnionSourceRawNumerator C R (n + 3) Q.a V eta h j) x =
          ∑ y : Fin (n + 3) → Fin 3, completeSourceRawNumerator (C.densityLower + (M : ℝ)⁻¹) (C.densityUpper - (M : ℝ)⁻¹)
            lam ell N mu D M q Cfr Q.a V eta U p g w (c j) y ^ 2 :=
        Finset.sum_congr (by ext y; simp) fun y _ => by rw [hcanon y]; simp only [one_div]
      rw [hhs]
      let ad := C.densityLower + (M : ℝ)⁻¹; let bd := C.densityUpper - (M : ℝ)⁻¹
      have had' : 0 < ad := by simpa only [ad, one_div] using had
      have hab' : ad < bd := by simpa only [ad, bd, one_div] using hab
      have hpi' (i : Fin (n + 3)) : p i ∈ Icc ad bd := by simpa only [ad, bd, one_div] using hpi i
      have hlam : 0 ≤ lam := by unfold lam spatialInterpolationLambda; positivity
      let A (y) := highCardinalRawNumerator ad bd lam (max 1 (higherBandTargetScale d (n + 3) N mu)) D D q Cfr Q.a V eta U p g w (c j) y
      let B (y) := if M < n + 3 then ordinaryFineAliasFamilyRawAction (ordinaryFineAliasTargetSet d D ell N mu) ad bd lam ell
        (fun r => higherBandTargetScale d r N mu) M q Cfr Q.a V eta U p g w (c j) y else 0
      let P (y) := if M < n + 3 then finePairPairAliasAction ad bd ell N M q Cfr U p (c j)
        (fun v => highResponseProduct Q.a V eta g w (fun i => highFrameFeature (U i)) v y) else 0
      let F (y) := finePairEvenFieldAction ad bd ell N M q Cfr U p (c j)
        (fun v => highResponseProduct Q.a V eta g w (fun i => highFrameFeature (U i)) v y)
      have hA := highCardinalRawNumerator_sum_square_le_geometry (T := max 1 (higherBandTargetScale d (n + 3) N mu))
        ad bd had' hab' (le_max_left _ _) D D q (by omega) hnD hnD hnD hq1 Cfr Q.a V eta Q.ρ hfr1 Q.a_pos hen Q.ρ_pos.le hehalf
        U hUi p g w hpi' (fun i => hg (x i)) (fun i => hw (x i)) (c j) (highUnionSourceState_coefficient_ball C R G h j) hp_mass
      have hB : (∑ y, B y ^ 2) ≤ if M < n + 3 then ordinaryFineAliasFamilyResponseSquareEnvelope (F := D) (ordinaryFineAliasTargetSet d D ell N mu)
          M Rbound q C.densityLower C.densityUpper c0 Cfr Q.a Q.ρ eta ell (fun r => higherBandTargetScale d r N mu) U else 0 := by
        by_cases hMn : M < n + 3
        · simp only [B, ite_eq_left hMn]
          exact ordinaryFineAliasFamilyResponseSquareEnvelope_dominates _ C.densityLower C.densityUpper c0 ell _ C.densityLower_pos hab' htau hI q
            (by omega) Cfr Q.a V eta Q.ρ hfr1 Q.a_pos hen Q.ρ_pos.le hehalf U hUi (fun _ => p) (fun _ => g) (fun _ => w) (fun _ => c j)
            (fun _ => hpi') (fun _ => fun i => hg (x i)) (fun _ => fun i => hw (x i)) (fun _ => highUnionSourceState_coefficient_ball C R G h j) hp_mass
        · simp [B, hMn]
      have hP : (∑ y, P y ^ 2) ≤ if M < n + 3 then finePairAliasGeometryEnvelope ad bd ell N M q Cfr Q.a Q.ρ eta U else 0 := by
        by_cases hMn : M < n + 3
        · simp only [P, ite_eq_left hMn]
          exact finePairPairAliasAction_sum_square_le_geometry ad bd ell N had' hab' M q (by omega) Cfr Q.a V eta Q.ρ
            hfr1 Q.a_pos hen Q.ρ_pos.le hehalf U hUi p g w hpi' (c j) (highUnionSourceState_coefficient_ball C R G h j) (fun i => hg (x i)) (fun i => hw (x i)) hp_mass
        · simp [P, hMn]
      have hF := finePairEvenFieldAction_sum_square_le_geometry ad bd ell N had' hab' M q (by omega) Cfr Q.a V eta Q.ρ
        hfr1 Q.a_pos hen Q.ρ_pos.le hehalf U hUi p g w hpi' (c j) (highUnionSourceState_coefficient_ball C R G h j) (fun i => hg (x i)) (fun i => hw (x i)) hp_mass
      have hb (y) : completeSourceRawNumerator ad bd lam ell N mu D M q Cfr Q.a V eta U p g w (c j) y ^ 2 ≤ 4 * (A y ^ 2 + B y ^ 2 + P y ^ 2 + F y ^ 2) := by
        rw [completeSourceRawNumerator_higher_components ad bd lam ell N mu had' hab' hlam hell D M q (by omega) hnD hnu hFine
          Cfr Q.a V eta (by linarith) U hUi p g w hpi' (c j) y]
        change (A y + B y + P y + F y) ^ 2 ≤ _
        nlinarith only [sq_nonneg (A y - B y), sq_nonneg (P y - F y), sq_nonneg (A y + B y - P y - F y)]
      have hsum := Finset.sum_le_sum (s := Finset.univ) fun y _ => hb y
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
      exact hsum.trans (mul_le_mul_of_nonneg_left (add_le_add (add_le_add (add_le_add hA hB) hP) hF) (by norm_num))
    · simp only [completeSourceGeometryEnvelope, ite_eq_right hnD]
      have hChi : 0 ≤ Chi := (highSeparatedScoreExponentialConstant_pos Q.a Q.ρ C.densityUpper 1 1).le
      have hcap (y : Fin (n + 3) → Fin 3) :
          highUnionSourceRawNumerator C R (n + 3) Q.a V eta h j x y ^ 2 ≤ Chi ^ (2 * (n + 3)) * eta ^ 4 * (highRowTotalMass R.rowMass + 1) ^ 2 := by
        have h1 := completeSourceNumerator_all_count_bound C hD hq1 hM Cfr lam ell N mu hfr1 hellp hellN (by omega)
          j h Q.a V eta Q.ρ Q.a_pos hen Q.ρ_pos.le hehalf x g w (fun u => highLocalFrameFeature k j (x u))
          (fun u => hg (x u)) (fun u => hw (x u)) (fun v hv u => hprof v hv (x u)) hp_mass y
        have h2 := (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (mul_nonneg (pow_nonneg hChi _) (sq_nonneg _)) (by linarith [G.total_positive]))).mpr h1
        rw [sq_abs] at h2
        exact h2.trans_eq (by rw [mul_pow, mul_pow, ← pow_mul, mul_comm (n + 3) 2]; ring)
      unfold selectedRawSquareEnergy
      refine (Finset.sum_le_sum fun y _ => hcap y).trans_eq ?_
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
        Nat.cast_pow, Nat.cast_ofNat, nsmul_eq_mul]
      rw [mul_pow 3 (Chi ^ 2), ← pow_mul]; ring

end NearlyMinimax
