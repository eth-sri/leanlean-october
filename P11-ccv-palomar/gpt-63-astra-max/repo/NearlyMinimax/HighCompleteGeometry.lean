module

public import NearlyMinimax.HighCompleteSourceTail

@[expose] public section

noncomputable section
set_option maxHeartbeats 1800000
open MeasureTheory Set

namespace NearlyMinimax

section
/-! A deterministic measurable integrable full-count spatial envelope for
complete source scores, including empty/singleton cancellation, the genuine
pair defect, matched higher counts, and the exterior-degree crude bound. -/

set_option backward.isDefEq.respectTransparency false

attribute [local instance] Classical.propDecidable

def completeSourceGeometryEnvelope {d : ℕ} (D M R q : ℕ)
    (aD bD c0 ell N mu C a rho eta Chi Bl : ℝ) : (n : ℕ) → (Fin n → Covariate d) → ℝ
  | 0, _ => 0
  | 1, _ => 0
  | 2, U => finePairCountTwoGeometryEnvelope (bD-(M : ℝ)⁻¹) a rho eta N U
  | n+3, U => if n+3 ≤ D then
      completeSourceHigherGeometryEnvelope (D := D) aD bD c0 ell N mu M R q C a rho eta U
    else (3*Chi^2)^(n+3)*eta^4*(Bl+1)^2

variable {d : ℕ} (ad bd T0 : ℝ) {D M R q : ℕ} {aD bD c0 ell N mu C a rho eta Chi Bl : ℝ}
  {n : ℕ}

theorem completeSourceGeometryEnvelope_nonneg
    {U : Fin n → Covariate d} :
    0 ≤ completeSourceGeometryEnvelope D M R q aD bD c0 ell N mu C a rho eta Chi Bl n U := by
  rcases n with _|_|_|n
  · norm_num [completeSourceGeometryEnvelope]
  · norm_num [completeSourceGeometryEnvelope]
  · change 0 ≤ finePairCountTwoGeometryEnvelope (bD - ((↑M)⁻¹)) a rho eta N U
    unfold finePairCountTwoGeometryEnvelope; positivity
  · try simp only [completeSourceGeometryEnvelope]
    split_ifs
    · exact completeSourceHigherGeometryEnvelope_nonneg _ _ _ _ _ _ _ _ _ _ _ _ _ _
    positivity

theorem completeSourceGeometryEnvelope_integrable [NeZero d] (hd : 5 ≤ d)
    (D M R q : ℕ) (aD bD c0 ell N mu C a rho eta Chi Bl : ℝ)
    (hell : 1 ≤ ell) (hN : ell ≤ N) (n : ℕ) :
    Integrable (completeSourceGeometryEnvelope (d := d) D M R q aD bD c0 ell N mu C a rho eta Chi Bl n)
      (fullSpatialPatchDesign d n) := by
  rcases n with _|_|_|n
  · simp
  · exact integrable_zero _ _ _
  · exact (finePairCountTwoGeometryEnvelope_integrable_and_le (by omega) _ _ _ _
      (lt_of_lt_of_le zero_lt_one (hell.trans hN))).1
  · change Integrable (fun U : Fin (n+3) → Covariate d => if n+3 ≤ D then
      completeSourceHigherGeometryEnvelope (D := D) aD bD c0 ell N mu M R q C a rho eta U
      else (3*Chi^2)^(n+3)*eta^4*(Bl+1)^2) (fullSpatialPatchDesign d (n+3))
    split_ifs
    · let n := n + 3
      have hn : 2 ≤ n := by omega
      have hA := (cardinalGeometryEnvelope_integrable_and_le (F := D) hd hn q (bD-(M : ℝ)⁻¹) C a rho eta
        (T := max 1 (higherBandTargetScale d n N mu)) (le_max_left _ _)).1
      have hF := (fineFieldGeometryEnvelope_integrable_and_le (d := d) (n := n) (by omega)
        (aD+(M : ℝ)⁻¹) (bD-(M : ℝ)⁻¹) ell N (lt_of_lt_of_le zero_lt_one hell) M q C a rho eta).1
      unfold completeSourceHigherGeometryEnvelope
      split_ifs
      · exact (((hA.add
        (ordinaryFineAliasFamilyResponseSquareEnvelope_integrable (n := n) (F := D) hd M R q aD bD c0 C a rho eta ell hell (fun r hr => by
            have h := (Finset.mem_filter.mp hr).2
            grind))).add
        (finePairAliasGeometryEnvelope_integrable_and_le (d := d) (n := n) (by omega)
          (aD+(M : ℝ)⁻¹) (bD-(M : ℝ)⁻¹) (lt_of_lt_of_le zero_lt_one hell) hN M q C a rho eta).1).add hF).const_mul 4
      · exact by simpa only [Pi.add_apply, add_zero] using (hA.add hF).const_mul 4
    · exact integrable_const _

theorem completeSourceGeometryEnvelope_pair_integral_le
    (hd : 0 < d) (hN : 0 < N) :
    (∫ U, completeSourceGeometryEnvelope (d := d) D M R q aD bD c0 ell N mu C a rho eta Chi Bl 2 U
      ∂fullSpatialPatchDesign d 2) ≤ 9*finePairCountTwoSpatialBudget d (bD-(M : ℝ)⁻¹) a rho eta N :=
    (finePairCountTwoGeometryEnvelope_integrable_and_le hd _ _ _ _ hN).2

theorem fineFieldGeometryEnvelope_count_three
    (M q : ℕ) (C a rho eta : ℝ) (U : Fin 3 → Covariate d) :
    fineFieldGeometryEnvelope ad bd T0 N M q C a rho eta U = 0 := by
  have hs : ((Finset.univ : Finset (Fin 3)).powerset).filter
      (fun S => 4 ≤ S.card ∧ Even S.card) = ∅ := rfl
  unfold fineFieldGeometryEnvelope
  rw [hs]
  simp
end

section
/-! Direct original-model response identities for the canonical complete
source. Uniform ternary positivity is derived from the actual periodic
field, and low-count cancellation has no supplied response guard. -/

set_option backward.isDefEq.respectTransparency false

attribute [local instance] Classical.propDecidable
attribute [local irreducible] highUnionSourceDensity highUnionSourceState historyMarkedAppend

theorem completeSource_original_response_exact_and_low_counts {d : ℕ} [NeZero d]
    {C : ModelConstants d} (Q : LowSmoothnessTernaryConstants C) :
    ∃ Cfr0 eta0 : ℝ, 1 ≤ Cfr0 ∧ 0 < eta0 ∧
      ∀ k D M q : ℕ, ∀ (_ : NeZero k), ∀ (_ : LinearOrder (HighWindowLabels d k)),
      4 ≤ k → 3 ≤ D → 1 ≤ q → highCenterResolutionThreshold C ≤ (M : ℝ) →
      ∀ Cfr lam ell N mu cf : ℝ, Cfr0 ≤ Cfr → 0 < ell → ell < N → 0 ≤ cf →
      cf*(k : ℝ)^(-C.smoothness) ≤ eta0 →
      ∀ V : ℝ, |V-Q.v| ≤ Q.ρ → ∀ j : HighWindowLabels d k,
      ∀ h : HistoryMarked (fun i j => j ∈ highNeighborLabels i)
        (HighUnionMark (SourceRowMark d D M q (C.densityLower+1/(M : ℝ))
          (C.densityUpper-1/(M : ℝ)) Cfr lam ell N mu)),
      ∀ n : ℕ, ∀ x : Fin n → Covariate d, (∀ i, x i ∈ highTorusPatch d k j) →
      ∀ y : Fin n → Fin 3,
      let R := completeSourceRows C k D M q Cfr lam ell N mu
      let eta := cf*(k : ℝ)^(-C.smoothness)
      let c := (highUnionSourceState C R h).2
      highUnionSourceMarkedNumerator C R Q.a V eta j h x y =
        completeSourceRawNumerator (C.densityLower+1/(M : ℝ)) (C.densityUpper-1/(M : ℝ))
          lam ell N mu M q Cfr Q.a V eta (fun i => highLocalCoordinates j (x i))
          (fun i => highUnionSourceDensity C R h (x i))
          (fun i => highLocalFieldWithout eta c j (x i))
          (fun i => highPeriodicTensor j (x i)) (c j) y ∧
        (n ≤ 1 → highUnionSourceMarkedNumerator C R Q.a V eta j h x y = 0) := by
  obtain ⟨Cfr0,eta0,hfr0,heta0,hguards⟩ := completeSource_original_local_guards Q
  refine ⟨Cfr0,eta0,hfr0,heta0,?_⟩
  intro k D M q hk0 horder hk hD hq hM Cfr lam ell N mu cf hfr hell hellN hcf heta V hV j h n x hx y
  letI := hk0
  letI := horder
  let R := completeSourceRows C k D M q Cfr lam ell N mu
  let eta := cf*(k : ℝ)^(-C.smoothness)
  let c := (highUnionSourceState C R h).2
  let U := fun i : Fin n => highLocalCoordinates j (x i)
  let p := fun i : Fin n => highUnionSourceDensity C R h (x i)
  let g := fun i : Fin n => highLocalFieldWithout eta c j (x i)
  let w := fun i : Fin n => highPeriodicTensor j (x i)
  have hfr1 := hfr0.trans hfr
  have hmass (v : HighFrameIndex d D → ℝ) (hv : ∑ γ, |v γ| ≤ Cfr⁻¹) (i : Fin n) (b : Fin 3) :
      0 ≤ ternaryMass Q.a
        (coefficientRegression eta g w (fun u : Fin n => highLocalFrameFeature j (x u)) v i) V b := by
    have hf := (hguards k D M q hk0 horder hk hD hq hM Cfr lam ell N mu cf hfr hell hellN hcf heta h).ternary_floor Q hV j v hv (x i) b
    exact Q.c_pos.le.trans hf
  have he :
      highMarkedLocalScoreNumerator (highUnionLaw R (highCenterMix C))
        (highUnionActivation R (highCenterMix C)) Q.a V eta
        (fun u => highUnionSourceDensity C R h (x u))
        (fun e u => highUnionSourceResetDensity C R j h e (x u))
        (highUnionSourceResetCoefficient C R j h) g w (fun u : Fin n => highLocalFrameFeature (D := D) j (x u))
          ((highUnionSourceState C R h).2 j) y =
        completeSourceRawNumerator (C.densityLower+1/(M : ℝ))
          (C.densityUpper-1/(M : ℝ)) lam ell N mu M q Cfr Q.a V eta U
          (fun u => highUnionSourceDensity C R h (x u)) g w ((highUnionSourceState C R h).2 j) y := by
    unfold highMarkedLocalScoreNumerator completeSourceRawNumerator
    rw [completeSourceResponseAction_eq_signed_first_action hD hq hM
      hfr1 hell hellN hx Q.a_pos.ne' hmass]
    rfl
  change highUnionSourceMarkedNumerator C R Q.a V eta j h x y =
    completeSourceRawNumerator _ _ lam ell N mu M q Cfr Q.a V eta U p g w (c j) y at he
  refine ⟨he,?_⟩
  intro hn
  rw [he]
  obtain ⟨ha,hab⟩ := high_source_interval_numeric C hM
  have hp (i : Fin n) :=
    highUnionSourceDensity_interval C R
      (completeSourceRows_guards C k D M q hD hq hM Cfr lam ell N mu hfr1 hell hellN) h (x i)
  have hU (i : Fin n) (r : Fin d) : |U i r| ≤ 2 :=
    (highLocalCoordinates_abs_le_one j (x i) r).trans (by norm_num)
  have hcases : n = 0 ∨ n = 1 := by omega
  rcases hcases with rfl | rfl
  · let ad := C.densityLower + (1 / (↑M))
    let bd := C.densityUpper - (1 / (↑M))
    have hD : 1 ≤ D := by omega
    let c := c j
    unfold completeSourceRawNumerator
    rw [completeSourceSignedFirstAction_eq_family,
      finePairThreeRowFirstAction_small_count (by omega) ha hab hD
        (fun i => Fin.elim0 i),
      singletonFirstAction_zero_other_count ha hab hD (by omega) (by omega) (fun i => Fin.elim0 i),
      higherBandFamilyFirstAction_zero_small_count ad bd lam ell N mu ha hab M q hD
        (by omega) (by omega) Cfr U (fun i => Fin.elim0 i) p (fun i => Fin.elim0 i) c]
    simp
  · let ad := C.densityLower + (1 / (↑M))
    let bd := C.densityUpper - (1 / (↑M))
    have hD : 1 ≤ D := by omega
    let c := c j
    unfold completeSourceRawNumerator
    rw [completeSourceSignedFirstAction_eq_family,
      finePairThreeRowFirstAction_small_count (by omega) ha hab hD hp,
      higherBandFamilyFirstAction_zero_small_count ad bd lam ell N mu ha hab M q hD
        hD (by omega) Cfr U hU p hp c,
      singletonFirstAction_response_heat ha hab hD hq (by linarith) hp]
    ring
end

section
/-! Actual count-two radial cancellation in the original canonical
periodic-field source, with all response positivity guards derived. -/

set_option backward.isDefEq.respectTransparency false

attribute [local instance] Classical.propDecidable
attribute [local irreducible] highUnionSourceDensity highUnionSourceState historyMarkedAppend

theorem completeSource_original_count_two {d : ℕ} [NeZero d]
    {C : ModelConstants d} (Q : LowSmoothnessTernaryConstants C) :
    ∃ Cfr0 eta0 : ℝ, 1 ≤ Cfr0 ∧ 0 < eta0 ∧
      ∀ k D M q : ℕ, ∀ (_ : NeZero k), ∀ (_ : LinearOrder (HighWindowLabels d k)),
      4 ≤ k → 3 ≤ D → 2 ≤ q → highCenterResolutionThreshold C ≤ (M : ℝ) →
      ∀ Cfr lam ell N mu cf : ℝ, Cfr0 ≤ Cfr → 0 < ell → ell < N → 0 ≤ cf →
      cf*(k : ℝ)^(-C.smoothness) ≤ eta0 →
      ∀ V : ℝ, |V-Q.v| ≤ Q.ρ → ∀ j : HighWindowLabels d k,
      ∀ h : HistoryMarked (fun i j => j ∈ highNeighborLabels i)
        (HighUnionMark (SourceRowMark d D M q (C.densityLower+1/(M : ℝ))
          (C.densityUpper-1/(M : ℝ)) Cfr lam ell N mu)),
      ∀ x : Fin 2 → Covariate d, (∀ i, x i ∈ highTorusPatch d k j) →
      ∀ y : Fin 2 → Fin 3,
      let R := completeSourceRows C k D M q Cfr lam ell N mu
      let eta := cf*(k : ℝ)^(-C.smoothness)
      let c := (highUnionSourceState C R h).2
      let U := fun i : Fin 2 => highLocalCoordinates j (x i)
      let g := fun i : Fin 2 => highLocalFieldWithout eta c j (x i)
      let w := fun i : Fin 2 => highPeriodicTensor j (x i)
      highUnionSourceMarkedNumerator C R Q.a V eta j h x y =
        eta^2*w 0*w 1*highUnionSourceDensity C R h (x 0)*highUnionSourceDensity C R h (x 1)*
        ((1+N*exactEuclideanDistance (U 0) (U 1))*Real.exp (-(N*exactEuclideanDistance (U 0) (U 1))))*
        ternaryMeanDerivative Q.a (coefficientRegression eta g w (fun i => highFrameFeature (U i)) (c j) 0) (y 0)*
        ternaryMeanDerivative Q.a (coefficientRegression eta g w (fun i => highFrameFeature (U i)) (c j) 1) (y 1) := by
  obtain ⟨Cfr0,eta0,hfr0,heta0,hresponse⟩ := completeSource_original_response_exact_and_low_counts Q
  refine ⟨Cfr0,eta0,hfr0,heta0,?_⟩
  intro k D M q hk0 horder hk hD hq hM Cfr lam ell N mu cf hfr hell hellN hcf heta V hV j h x hx y
  letI := hk0
  letI := horder
  let R := completeSourceRows C k D M q Cfr lam ell N mu
  let eta := cf*(k : ℝ)^(-C.smoothness)
  let c := (highUnionSourceState C R h).2
  let U := fun i : Fin 2 => highLocalCoordinates j (x i)
  let p := fun i : Fin 2 => highUnionSourceDensity C R h (x i)
  let g := fun i : Fin 2 => highLocalFieldWithout eta c j (x i)
  let w := fun i : Fin 2 => highPeriodicTensor j (x i)
  have he := (hresponse k D M q hk0 horder hk hD (by omega) hM Cfr lam ell N mu cf
    hfr hell hellN hcf heta V hV j h 2 x hx y).1
  obtain ⟨ha,hab⟩ := high_source_interval_numeric C hM
  have hM2 : 2 ≤ M := by exact_mod_cast (highCenterResolution_guards C hM).1
  have hp (i : Fin 2) :=
    highUnionSourceDensity_interval C R
      (completeSourceRows_guards C k D M q hD (by omega) hM Cfr lam ell N mu
        (hfr0.trans hfr) hell hellN) h (x i)
  have hU (i : Fin 2) (r : Fin d) : |U i r| ≤ 2 :=
    (highLocalCoordinates_abs_le_one j (x i) r).trans (by norm_num)
  have hQ (i : Fin 2) :=
    highLocalCoordinates_abs_le_one j (x i)
  let ad := C.densityLower + (1 / (↑M))
  let bd := C.densityUpper - (1 / (↑M))
  let c' := c j
  apply he.trans
  unfold completeSourceRawNumerator
  rw [completeSourceSignedFirstAction_eq_family,
    singletonFirstAction_zero_other_count ha hab (by omega) (by omega) (by omega) hp,
    higherBandFamilyFirstAction_zero_small_count ad bd lam ell N mu ha hab M q (by omega)
      (by omega) (by omega) Cfr U hU p hp c']
  simp only [add_zero, Fin.prod_univ_two]
  exact finePairThreeRow_count_two_numerator hD ha hab hell.le hellN.le
    (by omega) hM2 hq Cfr Q.a V eta (by linarith) hQ hp g w c' y
end

section
/-! The higher-count universal geometry envelope dominates the actual
canonical complete source in the original periodic-frame model. Response
and coefficient legality are derived, rather than supplied as assumptions. -/

set_option backward.isDefEq.respectTransparency false

attribute [local instance] Classical.propDecidable
attribute [local irreducible] highUnionSourceDensity highUnionSourceState historyMarkedAppend

theorem completeSource_original_higher_geometry {d : ℕ} [NeZero d]
    {C : ModelConstants d} (Q : LowSmoothnessTernaryConstants C) :
    ∃ Cfr0 eta0 : ℝ, 1 ≤ Cfr0 ∧ 0 < eta0 ∧
      ∀ k D M q : ℕ, ∀ (_ : NeZero k), ∀ (_ : LinearOrder (HighWindowLabels d k)),
      4 ≤ k → 3 ≤ D → 1 ≤ q → highCenterResolutionThreshold C ≤ (M : ℝ) →
      ∀ Cfr c0 ell N mu cf : ℝ, Cfr0 ≤ Cfr → 1 ≤ ell → ell < N → 0 ≤ cf →
      cf*(k : ℝ)^(-C.smoothness) ≤ eta0 →
      shrunkDensityExponent C.densityLower C.densityUpper M ≤ c0 →
      (∀ j : Fin (D-2), 0 < higherBandTargetScale d (j.val+3) N mu) →
      (∀ j : Fin (D-2), ell < higherBandTargetScale d (j.val+3) N mu → j.val+3 ≤ M) →
      ∀ Rbound : ℕ, (∀ r ∈ ordinaryFineAliasTargetSet d D ell N mu, 1 ≤ r ∧ r ≤ Rbound) →
      ∀ V : ℝ, |V-Q.v| ≤ Q.ρ → ∀ j : HighWindowLabels d k,
      ∀ h : HistoryMarked (fun i j => j ∈ highNeighborLabels i)
        (HighUnionMark (SourceRowMark d D M q (C.densityLower+1/(M : ℝ))
          (C.densityUpper-1/(M : ℝ)) Cfr (spatialInterpolationLambda d) ell N mu)),
      ∀ n : ℕ, 3 ≤ n → n ≤ D → ∀ x : Fin n → Covariate d,
      (∀ i, x i ∈ highTorusPatch d k j) →
      let R := completeSourceRows C k D M q Cfr (spatialInterpolationLambda d) ell N mu
      let eta := cf*(k : ℝ)^(-C.smoothness)
      selectedRawSquareEnergy (highUnionSourceRawNumerator C R n Q.a V eta h j) x ≤
        completeSourceHigherGeometryEnvelope (D := D) C.densityLower C.densityUpper c0 ell N mu
          M Rbound q Cfr Q.a Q.ρ eta (highPatchProductChart j x) := by
  obtain ⟨CfrG,etaG,hfrG,hetaG,hguards⟩ := completeSource_original_local_guards Q
  obtain ⟨CfrR,etaR,hfrR,hetaR,hresponse⟩ := completeSource_original_response_exact_and_low_counts Q
  refine ⟨max CfrG CfrR, min etaG etaR, hfrG.trans (le_max_left _ _), lt_min hetaG hetaR,?_⟩
  intro k D M q hk0 horder hk hD hq hM Cfr c0 ell N mu cf hfr hell hellN hcf heta htau hnu hFine
    Rbound hI V hV j h n hn hnD x hx
  letI := hk0
  letI := horder
  let lam := spatialInterpolationLambda d
  let R := completeSourceRows C k D M q Cfr lam ell N mu
  let eta := cf*(k : ℝ)^(-C.smoothness)
  let c := (highUnionSourceState C R h).2
  let U := highPatchProductChart j x
  let p := fun i : Fin n => highUnionSourceDensity C R h (x i)
  let g := fun i : Fin n => highLocalFieldWithout eta c j (x i)
  let w := fun i : Fin n => highPeriodicTensor j (x i)
  have hfrg := (le_max_left CfrG CfrR).trans hfr
  have hfr1 := hfrG.trans hfrg
  have hellp := lt_of_lt_of_le zero_lt_one hell
  have H := hguards k D M q hk0 horder hk hD hq hM Cfr lam ell N mu cf hfrg hellp hellN hcf
    (heta.trans (min_le_left _ _)) h
  obtain ⟨had,hab⟩ := high_source_interval_numeric C hM
  have hUi (i : Fin n) (l : Fin d) : |U i l| ≤ 2 :=
    (highLocalCoordinates_abs_le_one j (x i) l).trans (by norm_num)
  have hpi (i : Fin n) :=
    highUnionSourceDensity_interval C R
      (completeSourceRows_guards C k D M q hD hq hM Cfr lam ell N mu hfr1 hellp hellN) h (x i)
  have hp (f : ℝ) (hf : |f| ≤ Q.ρ) (u : Fin 3) :=
    Q.c_pos.le.trans ((Q.legal f V hf hV).2.2.1 u)
  have hcap := completeSourceRawNumerator_higher_square_le_geometry
    C.densityLower_pos hell (by simpa only [one_div] using hab) htau hn hnD hq hnu hFine hI
    hfr1 Q.a_pos H.amplitude_nonneg Q.ρ_pos.le H.amplitude_half hUi p g w (by simpa only [one_div] using hpi)
    (fun i => H.without_abs j (x i)) (fun i => H.weight_abs j (x i)) (H.coefficient_ball j) hp
  have he (y : Fin n → Fin 3) : highUnionSourceRawNumerator C R n Q.a V eta h j x y =
      completeSourceRawNumerator (C.densityLower+1/(M : ℝ)) (C.densityUpper-1/(M : ℝ)) lam ell N mu M q Cfr Q.a V eta U p g w (c j) y :=
    (hresponse k D M q hk0 horder hk hD hq hM Cfr lam ell N mu cf ((le_max_right CfrG CfrR).trans hfr) hellp hellN hcf
      (heta.trans (min_le_right _ _))
      V hV j h n x hx y).1
  have hs : selectedRawSquareEnergy (highUnionSourceRawNumerator C R n Q.a V eta h j) x =
      ∑ y : Fin n → Fin 3, completeSourceRawNumerator (C.densityLower+1/(M : ℝ)) (C.densityUpper-1/(M : ℝ)) lam ell N mu M q Cfr Q.a V eta U p g w (c j) y^2 := by
    unfold selectedRawSquareEnergy
    apply Finset.sum_congr (by ext y; simp)
    intro y _
    rw [he]
  change selectedRawSquareEnergy (highUnionSourceRawNumerator C R n Q.a V eta h j) x ≤
    completeSourceHigherGeometryEnvelope (D := D) C.densityLower C.densityUpper c0 ell N mu M Rbound q Cfr Q.a Q.ρ eta U
  grind
end

section
/-! Uniform, actual canonical-source domination by the full-count geometry
H. No hypothesis asserts score boundedness or a stochastic covariance. -/

set_option backward.isDefEq.respectTransparency false

attribute [local instance] Classical.propDecidable
attribute [local irreducible] highUnionSourceDensity highUnionSourceState historyMarkedAppend

theorem completeSource_original_all_geometry {d : ℕ} [NeZero d]
    {C : ModelConstants d} (Q : LowSmoothnessTernaryConstants C) :
    ∃ Cfr0 eta0 : ℝ, 1 ≤ Cfr0 ∧ 0 < eta0 ∧
      ∀ k D M q : ℕ, ∀ (_ : NeZero k), ∀ (_ : LinearOrder (HighWindowLabels d k)),
      4 ≤ k → 3 ≤ D → 2 ≤ q → highCenterResolutionThreshold C ≤ (M : ℝ) →
      ∀ Cfr c0 ell N mu cf : ℝ, Cfr0 ≤ Cfr → 1 ≤ ell → ell < N → 0 ≤ cf →
      cf*(k : ℝ)^(-C.smoothness) ≤ eta0 →
      shrunkDensityExponent C.densityLower C.densityUpper M ≤ c0 →
      (∀ j : Fin (D-2), 0 < higherBandTargetScale d (j.val+3) N mu) →
      (∀ j : Fin (D-2), ell < higherBandTargetScale d (j.val+3) N mu → j.val+3 ≤ M) →
      ∀ Rbound : ℕ, (∀ r ∈ ordinaryFineAliasTargetSet d D ell N mu, 1 ≤ r ∧ r ≤ Rbound) →
      ∀ V : ℝ, |V-Q.v| ≤ Q.ρ → ∀ j : HighWindowLabels d k,
      ∀ h : HistoryMarked (fun i j => j ∈ highNeighborLabels i)
        (HighUnionMark (SourceRowMark d D M q (C.densityLower+1/(M : ℝ))
          (C.densityUpper-1/(M : ℝ)) Cfr (spatialInterpolationLambda d) ell N mu)),
      ∀ n : ℕ, ∀ x : Fin n → Covariate d, (∀ i, x i ∈ highTorusPatch d k j) →
      let R := completeSourceRows C k D M q Cfr (spatialInterpolationLambda d) ell N mu
      let eta := cf*(k : ℝ)^(-C.smoothness)
      let Chi := highSeparatedScoreExponentialConstant Q.a Q.ρ C.densityUpper 1 1
      selectedRawSquareEnergy (highUnionSourceRawNumerator C R n Q.a V eta h j) x ≤
        completeSourceGeometryEnvelope D M Rbound q C.densityLower C.densityUpper c0 ell N mu Cfr Q.a Q.ρ eta
          Chi (highRowTotalMass R.rowMass) n (highPatchProductChart j x) := by
  obtain ⟨CG,eG,hCG,heG,hguards⟩ := completeSource_original_local_guards Q
  obtain ⟨CR,eR,hCR,heR,hresponse⟩ := completeSource_original_response_exact_and_low_counts Q
  obtain ⟨CP,eP,hCP,heP,hpair⟩ := completeSource_original_count_two Q
  obtain ⟨CH,eH,hCH,heH,hhigher⟩ := completeSource_original_higher_geometry Q
  obtain ⟨CB,eB,hCB,heB,hcrude⟩ := completeSourceNumerator_original_field_bound Q
  let C0 := max (max CG CR) (max CP (max CH CB))
  let e0 := min (min eG eR) (min eP (min eH eB))
  have hG0 : CG ≤ C0 := (le_max_left _ _).trans (le_max_left _ _)
  have hR0 : CR ≤ C0 := (le_max_right _ _).trans (le_max_left _ _)
  have heR0 : e0 ≤ eR := (min_le_left _ _).trans (min_le_right _ _)
  refine ⟨C0,e0,hCG.trans hG0,lt_min (lt_min heG heR) (lt_min heP (lt_min heH heB)),?_⟩
  intro k D M q hk0 horder hk hD hq hM Cfr c0 ell N mu cf hfr hell hellN hcf heta htau hnu hFine
    Rbound hI V hV j h n x hx
  letI := hk0
  letI := horder
  let lam := spatialInterpolationLambda d
  let R := completeSourceRows C k D M q Cfr lam ell N mu
  let eta := cf*(k : ℝ)^(-C.smoothness)
  let c := (highUnionSourceState C R h).2
  let U := highPatchProductChart j x
  let p := fun i : Fin n => highUnionSourceDensity C R h (x i)
  let g := fun i : Fin n => highLocalFieldWithout eta c j (x i)
  let w := fun i : Fin n => highPeriodicTensor j (x i)
  let Chi := highSeparatedScoreExponentialConstant Q.a Q.ρ C.densityUpper 1 1
  have hellp := lt_of_lt_of_le zero_lt_one hell
  have H := hguards k D M q hk0 horder hk hD (by omega) hM Cfr lam ell N mu cf
    (hG0.trans hfr) hellp hellN hcf (heta.trans ((min_le_left _ _).trans (min_le_left _ _))) h
  have G := completeSourceRows_guards C k D M q hD (by omega) hM Cfr lam ell N mu
    (hCG.trans (hG0.trans hfr)) hellp hellN
  change selectedRawSquareEnergy (highUnionSourceRawNumerator C R n Q.a V eta h j) x ≤
    completeSourceGeometryEnvelope D M Rbound q C.densityLower C.densityUpper c0 ell N mu Cfr Q.a Q.ρ eta
      Chi (highRowTotalMass R.rowMass) n U
  rcases n with _|_|_|n
  · have hz (y : Fin 0 → Fin 3) := (hresponse k D M q hk0 horder hk hD (by omega) hM Cfr lam ell N mu cf
      (hR0.trans hfr) hellp hellN hcf (heta.trans heR0) V hV j h 0 x hx y).2 (by omega)
    change selectedRawSquareEnergy (highUnionSourceRawNumerator C R 0 Q.a V eta h j) x ≤ 0
    simp only [selectedRawSquareEnergy]
    apply le_of_eq
    apply Finset.sum_eq_zero
    intro y _
    change highUnionSourceMarkedNumerator C R Q.a V eta j h x y^2 = 0
    rw [hz, zero_pow (by decide : 2 ≠ 0)]
  · have hz (y : Fin 1 → Fin 3) := (hresponse k D M q hk0 horder hk hD (by omega) hM Cfr lam ell N mu cf
      (hR0.trans hfr) hellp hellN hcf (heta.trans heR0) V hV j h 1 x hx y).2 (by omega)
    change selectedRawSquareEnergy (highUnionSourceRawNumerator C R 1 Q.a V eta h j) x ≤ 0
    simp only [selectedRawSquareEnergy]
    apply le_of_eq
    apply Finset.sum_eq_zero
    intro y _
    change highUnionSourceMarkedNumerator C R Q.a V eta j h x y^2 = 0
    rw [hz, zero_pow (by decide : 2 ≠ 0)]
  · obtain ⟨had,hab⟩ := high_source_interval_numeric C hM
    have hM2 : 2 ≤ M := by exact_mod_cast (highCenterResolution_guards C hM).1
    have hpi (i : Fin 2) :=
      highUnionSourceDensity_interval C R G h (x i)
    have hUi (i : Fin 2) := highLocalCoordinates_abs_le_one j (x i)
    have hf (i : Fin 2) :=
      H.regression_abs j (c j) (H.coefficient_ball j) (x i)
    have he (y : Fin 2 → Fin 3) : highUnionSourceRawNumerator C R 2 Q.a V eta h j x y =
        finePairCountTwoRawNumerator (C.densityLower+1/(M : ℝ)) (C.densityUpper-1/(M : ℝ)) ell N D M q
          Cfr Q.a V eta U p g w (c j) y := by
      have hp := hpair k D M q hk0 horder hk hD hq hM Cfr lam ell N mu cf
        (((le_max_left _ _).trans (le_max_right _ _)).trans hfr) hellp hellN hcf (heta.trans ((min_le_right _ _).trans (min_le_left _ _))) V hV j h x hx y
      change highUnionSourceRawNumerator C R 2 Q.a V eta h j x y = _ at hp
      exact hp.trans
        (finePairThreeRow_count_two_numerator hD had hab hellp.le hellN.le (by omega) hM2 hq Cfr Q.a V eta (by linarith) hUi hpi g w (c j) y).symm
    have hcap := finePairCountTwoRawNumerator_sum_square_le_geometry hD had hab hellp.le hellN.le
      D M q (by omega) hM2 hq Cfr Q.a V eta Q.ρ (by linarith) Q.a_pos Q.ρ_pos.le U hUi hpi (fun i => H.weight_abs j (x i)) hf
    change selectedRawSquareEnergy (highUnionSourceRawNumerator C R 2 Q.a V eta h j) x ≤
      finePairCountTwoGeometryEnvelope (C.densityUpper-(M : ℝ)⁻¹) Q.a Q.ρ eta N U
    have hs : selectedRawSquareEnergy (highUnionSourceRawNumerator C R 2 Q.a V eta h j) x =
        ∑ y : Fin 2 → Fin 3, finePairCountTwoRawNumerator (C.densityLower+1/(M : ℝ))
          (C.densityUpper-1/(M : ℝ)) ell N D M q Cfr Q.a V eta U p g w (c j) y^2 := by
      unfold selectedRawSquareEnergy
      apply Finset.sum_congr (by ext y; simp)
      simp [*]
    exact hs.trans_le (by simpa only [one_div] using hcap)
  · by_cases hnD : n+3 ≤ D
    · change selectedRawSquareEnergy (highUnionSourceRawNumerator C R (n+3) Q.a V eta h j) x ≤
        if n+3 ≤ D then completeSourceHigherGeometryEnvelope (D := D) C.densityLower C.densityUpper c0 ell N mu
          M Rbound q Cfr Q.a Q.ρ eta U else (3*Chi^2)^(n+3)*eta^4*(highRowTotalMass R.rowMass+1)^2
      rw [if_pos hnD]
      exact hhigher k D M q hk0 horder hk hD (by omega) hM Cfr c0 ell N mu cf
        ((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hfr) hell hellN hcf (heta.trans
          ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))) htau hnu hFine Rbound hI V hV j h (n+3) (by omega) hnD x hx
    · change selectedRawSquareEnergy (highUnionSourceRawNumerator C R (n+3) Q.a V eta h j) x ≤
        if n+3 ≤ D then completeSourceHigherGeometryEnvelope (D := D) C.densityLower C.densityUpper c0 ell N mu
          M Rbound q Cfr Q.a Q.ρ eta U else (3*Chi^2)^(n+3)*eta^4*(highRowTotalMass R.rowMass+1)^2
      rw [if_neg hnD]
      apply crude_raw_square_energy_pointwise
      · exact (show 0 < highSeparatedScoreExponentialConstant Q.a Q.ρ C.densityUpper 1 1 by
          unfold highSeparatedScoreExponentialConstant
          positivity).le
      · exact G.total_positive.le
      · intro z y
        exact hcrude k D M q (n+3) hk0 horder hk hD (by omega) (by omega) hM Cfr lam ell N mu cf
          ((((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hfr) hellp hellN hcf (heta.trans
            ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))) V hV j h z y
end

section
/-! Exact passage from the actual finite window/design count sum to the
local factorial series, retaining the geometric overlap and window factors. -/

set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable

variable {d k n : ℕ} [NeZero k]

theorem highWindowLabels_card :
    Fintype.card (HighWindowLabels d k) = k ^ d := by
  simp

end

/-! Finite count partition used by the original sample-design Fisher sum.
It retains the radial count two, the actual refined counts through D, and
the exterior-degree tail without imposing a relation between n and D. -/

section
variable {x : ℝ} (hx : 0 ≤ x) (n D : ℕ) (hD : 3 ≤ D) (M : ℕ) {f : ℕ → ℝ}
  (hf : ∀ r, 0 ≤ f r)
include hf

theorem finite_refined_sum_le_start_two :
    (∑ j ∈ Finset.range (D-2), f (3+j)) ≤
      ∑ j ∈ Finset.range (D-1), f (2+j) := by
  apply Finset.sum_le_sum_of_injOn (fun j => j+1)
  · intro i _ j _ hij
    change i+1=j+1 at hij
    omega
  · intro j hj
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hj
    simp only [Finset.mem_range] at hi ⊢
    omega
  · intro j _
    exact le_of_eq (by congr 1; omega)
  simp [*]

theorem finite_refined_gated_sum_le_tail :
    (∑ j ∈ Finset.range (D-2), if M<3+j then f (3+j) else 0) ≤
      ∑ j ∈ Finset.range (D-M), f (M+1+j) := by
  classical
  rw [← Finset.sum_filter]
  apply Finset.sum_le_sum_of_injOn (fun j => 3+j-(M+1))
  · intro i hi j hj hij
    change 3+i-(M+1)=3+j-(M+1) at hij
    have hi' := (Finset.mem_filter.mp hi).2
    have hj' := (Finset.mem_filter.mp hj).2
    omega
  · intro j hj
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hj
    rcases Finset.mem_filter.mp hi with ⟨hi,hiM⟩
    simp only [Finset.mem_range] at hi ⊢
    omega
  · intro j hj
    have hjM := (Finset.mem_filter.mp hj).2
    exact le_of_eq (by congr 1; omega)
  simp [*]

omit hf
include hD

omit hD
include hx

theorem finite_count_energy_from_blocks (hD : 2 ≤ D)
    {e : ℕ → ℝ} (he : ∀ r, 0 ≤ e r) (he0 : e 0 = 0) (he1 : e 1 = 0)
    {E2 Eref Etail : ℝ}
    (h2 : poissonCountWeight x 2 * e 2 ≤ E2)
    (href : (∑ r ∈ Finset.range (D-2), poissonCountWeight x (3+r) * e (3+r)) ≤ Eref)
    (htail : (∑ r ∈ Finset.range (n+1), poissonCountWeight x (D+1+r) * e (D+1+r)) ≤ Etail) :
    (∑ r ∈ Finset.range (n+1), poissonCountWeight x r * e r) ≤ E2+Eref+Etail := by
  have hf (r : ℕ) :=
    mul_nonneg (@poissonCountWeight_nonneg _ hx r) (he r)
  have hprefix : (∑ r ∈ Finset.range (D+1), poissonCountWeight x r * e r) ≤ E2+Eref := by
    have hlen : D+1 = 3+(D-2) := by omega
    rw [hlen, Finset.sum_range_add]
    have hthree : (∑ r ∈ Finset.range 3, poissonCountWeight x r * e r) =
        poissonCountWeight x 2 * e 2 := by
      simp [Finset.sum_range_succ, he0, he1]
    linarith
  trans ∑ r ∈ Finset.range ((D+1)+(n+1)), poissonCountWeight x r * e r
  · apply Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono (by omega))
    simp [*]
  trans (∑ r ∈ Finset.range (D+1), poissonCountWeight x r * e r) +
      (∑ r ∈ Finset.range (n+1), poissonCountWeight x (D+1+r) * e (D+1+r))
  · rw [Finset.sum_range_add]
  exact add_le_add hprefix htail

end

section
/-! Factorial integration of the genuine deterministic spatial envelopes.
All constants in these bounds precede the count and cutoff quantifiers. -/

set_option backward.isDefEq.respectTransparency false

theorem poissonCountWeight_mul_pow (x a : ℝ) (r : ℕ) :
    poissonCountWeight x r * a^r = poissonCountWeight (a*x) r := by
  unfold poissonCountWeight
  ring

theorem higherBandTargetScale_max_eq_matched {d r : ℕ} (hr : 2 ≤ r) (N mu : ℝ) :
    max 1 (higherBandTargetScale d r N mu) = matchedCardinalTargetCutoff d (r-2) N mu := by
  unfold higherBandTargetScale matchedCardinalTargetCutoff
  simp [*]

def cardinalGeometryFactorialConstant (d q : ℕ) (B C a rho Cs : ℝ) : ℝ :=
  cardinalInterpolationFactorialConstant d B a (3*Cs) +
    cardinalTaylorFactorialConstant d q B C a rho (3*Cs)

variable {d D : ℕ} [NeZero d] (hd : 5 ≤ d) (hD : 3 ≤ D) {aD bD ad bd c0 K : ℝ}
  (haD : 0 < aD) (had : aD ≤ ad) (hbd : bd ≤ bD) (hab : ad < bd)
  (htau : exteriorTau ((ad+bd)/(bd-ad)) ≤ c0) (hc0 : 0 ≤ c0) (hK : 0 ≤ K) (M q : ℕ)
  (C a rho eta ell N Cs mu : ℝ)
include hd hD haD had hbd hab htau

theorem finite_fine_field_geometry_budget_le
    (hell : 0 < ell)
    (hCs : 0 ≤ Cs) (hmu : 0 ≤ mu) (hmu1 : mu ≤ 1) :
    (∑ j ∈ Finset.range (D-2), poissonCountWeight (Cs*mu) (3+j) *
      ∫ U, fineFieldGeometryEnvelope (d := d) (n := 3+j) ad bd ell N M q C a rho eta U
        ∂fullSpatialPatchDesign d (3+j)) ≤
      finePairFieldFactorialConstant d q aD bD C a rho c0 (3*Cs) * eta^4 *
        Real.exp (2*exteriorTau ((ad+bd)/(bd-ad))*M) * (ell^(2-(d : ℝ)))^2 * mu^4 := by
  let f := fun r => poissonCountWeight (Cs*mu) r *
    ∫ U, fineFieldGeometryEnvelope (d := d) (n := r) ad bd ell N M q C a rho eta U
      ∂fullSpatialPatchDesign d r
  have hf3 : f 3=0 := by
    simp [f, fineFieldGeometryEnvelope_count_three]
  change (∑ j ∈ Finset.range (D-2), f (3+j)) ≤ _
  rw [(show (∑ j ∈ Finset.range (D-2), f (3+j)) = ∑ j ∈ Finset.range (D-3), f (4+j) by
    rw [show D-2=(D-3)+1 by omega, Finset.sum_range_succ']
    grind)]
  have hmajor : (∑ j ∈ Finset.range (D-3), f (4+j)) ≤
      ∑ j ∈ Finset.range (D-3), poissonCountWeight ((3*Cs)*mu) (4+j) *
        finePairEvenActionSpatialBudget d (4+j) M q ad bd C a rho eta ell := by
    apply Finset.sum_le_sum
    intro j _
    convert mul_le_mul_of_nonneg_left
        (fineFieldGeometryEnvelope_integrable_and_le (d := d) (n := 4+j) (by omega)
          ad bd ell N hell M q C a rho eta).2
        (poissonCountWeight_nonneg (by positivity : 0 ≤ Cs*mu)) using 1
    try dsimp [f]
    rw [← mul_assoc, poissonCountWeight_mul_pow]
    ring
  apply hmajor.trans
  let J := D-3
  have hCs : 0 ≤ (3*Cs) := by positivity
  let P := finePairUniformSpatialPrefactor d q aD bD C a rho c0 * eta^4 *
    Real.exp (2*exteriorTau ((ad+bd)/(bd-ad))*M) * (ell^(2-(d : ℝ)))^2
  have hP : 0 ≤ P := by dsimp [P]; positivity [finePairUniformSpatialPrefactor_nonneg d q aD bD C a rho c0]
  have h := finite_polynomial_field_count_tail_le hP hCs (finePairFieldGeometricBase_nonneg d bD)
    hmu hmu1 12 J (fun n => finePairEvenActionSpatialBudget d n M q ad bd C a rho eta ell)
    (fun j _ => (finePairEvenActionSpatialBudget_uniform_geometric_le haD had hbd hab htau d
      (4+j) M q C a rho eta ell).trans_eq
      (by ring))
  exact h.trans_eq (by unfold finePairFieldFactorialConstant; ring)

omit hD
include hc0 hK

theorem finite_fine_pair_alias_geometry_budget_le
    (hN : 0 < N) (hell : ell=N*Real.exp (-c0*D)) (hell1 : 1 ≤ ell)
    (hellN : ell ≤ N) (hDM : (D : ℝ) ≤ K*M)
    (hCs : 0 ≤ Cs) (hmu : 0 ≤ mu) (hmu1 : mu ≤ 1) :
    (∑ j ∈ Finset.range (D-2), poissonCountWeight (Cs*mu) (3+j) *
      (if M<3+j then ∫ U, finePairAliasGeometryEnvelope (d := d) (n := 3+j)
        ad bd ell N M q C a rho eta U ∂fullSpatialPatchDesign d (3+j) else 0)) ≤
      finePairSaddleAliasFactorialConstant d q aD bD C a rho c0 K (3*Cs) *
        (eta^4*N^(4-(d : ℝ))) *
          poissonCountWeight (finePairSaddleAliasFactorialConstant d q aD bD C a rho c0 K (3*Cs)*mu) (M+1) := by
  let f := fun r => poissonCountWeight ((3*Cs)*mu) r *
    finePairAliasActionSpatialBudget d r M q ad bd C a rho eta ell
  have hf (r : ℕ) : 0 ≤ f r := by
    dsimp [f, finePairAliasActionSpatialBudget]
    have h := @poissonCountWeight_nonneg _ (by positivity : 0 ≤ (3*Cs)*mu) r
    have hK := spatialInverseFourConstant_nonneg d
    positivity
  have hmajor : (∑ j ∈ Finset.range (D-2), poissonCountWeight (Cs*mu) (3+j) *
      (if M<3+j then ∫ U, finePairAliasGeometryEnvelope (d := d) (n := 3+j)
        ad bd ell N M q C a rho eta U ∂fullSpatialPatchDesign d (3+j) else 0)) ≤
      ∑ j ∈ Finset.range (D-2), if M<3+j then f (3+j) else 0 := by
    apply Finset.sum_le_sum
    intro j _
    by_cases hMj : M<3+j
    · simp only [if_pos hMj]
      convert mul_le_mul_of_nonneg_left
          (finePairAliasGeometryEnvelope_integrable_and_le (d := d) (n := 3+j) (by omega)
            ad bd (lt_of_lt_of_le zero_lt_one hell1) hellN M q C a rho eta).2
          (poissonCountWeight_nonneg (by positivity : 0 ≤ Cs*mu)) using 1
      dsimp [f]
      rw [← mul_assoc, poissonCountWeight_mul_pow]
      congr 2
      ring
    simp [*]
  apply (hmajor.trans (finite_refined_gated_sum_le_tail D M hf)).trans
  have hd : 4 ≤ d := by omega
  let A := finePairUniformSpatialPrefactor d q aD bD C a rho c0 * 6*(2 : ℝ)^d*spatialInverseFourConstant d
  have hA : 0 ≤ A := by
    dsimp [A]
    positivity [finePairUniformSpatialPrefactor_nonneg d q aD bD C a rho c0,
      spatialInverseFourConstant_nonneg d]
  have hBase := finePairAliasGeometricBase_nonneg d bD
  unfold finePairSaddleAliasFactorialConstant
  apply finite_alias_energy_tail_le hA (by positivity : 0 ≤ eta^4*N^(4-(d : ℝ))) (by positivity)
    (by positivity) (by
        unfold finePairSaddleAliasExponent
        have hdR : (4 : ℝ) ≤ d := by exact_mod_cast hd
        positivity)
    hmu hmu1 M (D-M) (fun n => finePairAliasActionSpatialBudget d n M q ad bd C a rho eta ell)
  intro j _
  let n := M+1+j
  have h := finePairAliasActionSpatialBudget_uniform_geometric_le haD had hbd hab htau d n M q C a rho eta ell
    (by bound)
  have hm := mul_le_mul_of_nonneg_left (fine_pair_alias_cutoff_scale_le hd hN hell hc0 hK htau hDM)
    (by positivity : 0 ≤ A*finePairAliasGeometricBase d bD^n*(n : ℝ)^8*eta^4)
  have hm' := mul_le_mul_of_nonneg_right (@polynomial_count_factor_le n 8)
    (by positivity : 0 ≤ A*finePairAliasGeometricBase d bD^n*eta^4*N^(4-(d : ℝ))*
      Real.exp (finePairSaddleAliasExponent d c0 K*M))
  apply h.trans
  trans A*finePairAliasGeometricBase d bD^n*(n : ℝ)^8*eta^4 *
      (N^(4-(d : ℝ))*Real.exp (finePairSaddleAliasExponent d c0 K*M))
  · grind
  convert hm' using 1 <;> (try rw [mul_pow]) <;> ring
end

section
/-! Actual higher-count envelope integration and factorial assembly. The
only intermediate ordinary-family input is its genuine finite spatial
integral sum; the canonical module derives it from the constructed bands. -/

set_option backward.isDefEq.respectTransparency false

attribute [local instance] Classical.propDecidable

theorem completeSourceHigherGeometryEnvelope_integral_eq {d r D : ℕ} [NeZero d]
    (hd : 5 ≤ d) (hr : 2 ≤ r) (aD bD c0 ell N mu : ℝ) (M R q : ℕ)
    (C a rho eta : ℝ) (hell : 1 ≤ ell) (hellN : ell ≤ N) :
    (∫ U, completeSourceHigherGeometryEnvelope (d := d) (n := r) (D := D)
      aD bD c0 ell N mu M R q C a rho eta U ∂fullSpatialPatchDesign d r) =
      4*((∫ U, cardinalGeometryEnvelope (d := d) (n := r) (F := D) q (bD-(M : ℝ)⁻¹) C a rho eta
          (max 1 (higherBandTargetScale d r N mu)) U ∂fullSpatialPatchDesign d r) +
        (if M<r then ∫ U, ordinaryFineAliasFamilyResponseSquareEnvelope (F := D)
          (ordinaryFineAliasTargetSet d D ell N mu) M R q aD bD c0 C a rho eta ell
          (fun t => higherBandTargetScale d t N mu) U ∂fullSpatialPatchDesign d r else 0) +
        (if M<r then ∫ U, finePairAliasGeometryEnvelope (d := d) (n := r)
          (aD+(M : ℝ)⁻¹) (bD-(M : ℝ)⁻¹) ell N M q C a rho eta U ∂fullSpatialPatchDesign d r else 0) +
        (∫ U, fineFieldGeometryEnvelope (d := d) (n := r)
          (aD+(M : ℝ)⁻¹) (bD-(M : ℝ)⁻¹) ell N M q C a rho eta U ∂fullSpatialPatchDesign d r)) := by
  have hA := (cardinalGeometryEnvelope_integrable_and_le (d := d) (n := r) (F := D) hd hr q
    (bD-(M : ℝ)⁻¹) C a rho eta (T := max 1 (higherBandTargetScale d r N mu)) (le_max_left _ _)).1
  have hB := ordinaryFineAliasFamilyResponseSquareEnvelope_integrable (d := d) (n := r) (F := D) hd
    (I := ordinaryFineAliasTargetSet d D ell N mu) M R q aD bD c0 C a rho eta ell
    (T := fun t => higherBandTargetScale d t N mu) hell (fun t ht => by
      have h := (Finset.mem_filter.mp ht).2
      grind)
  have hP := (finePairAliasGeometryEnvelope_integrable_and_le (d := d) (n := r) (by omega)
    (aD+(M : ℝ)⁻¹) (bD-(M : ℝ)⁻¹) (lt_of_lt_of_le zero_lt_one hell) hellN M q C a rho eta).1
  have hF := (fineFieldGeometryEnvelope_integrable_and_le (d := d) (n := r) (by omega)
    (aD+(M : ℝ)⁻¹) (bD-(M : ℝ)⁻¹) ell N (lt_of_lt_of_le zero_lt_one hell) M q C a rho eta).1
  unfold completeSourceHigherGeometryEnvelope
  by_cases hMr : M<r
  · simp only [if_pos hMr]
    rw [integral_const_mul]
    have h1 := integral_add ((hA.add hB).add hP) hF
    have h2 := integral_add (hA.add hB) hP
    have h3 := integral_add hA hB
    simp only [Pi.add_apply] at h1 h2 h3
    linarith
  · simp only [if_neg hMr,add_zero]
    rw [integral_const_mul,integral_add hA hF]

theorem finite_complete_higher_geometry_energy_le {d D : ℕ} [NeZero d]
    (hd : 5 ≤ d) (hD : 3 ≤ D) (aD bD c0 K ell N mu : ℝ) (M R q : ℕ)
    (C a rho eta Cs Eord : ℝ) (haD : 0 < aD) (ha : 0 < a)
    (hshrink : aD+(M : ℝ)⁻¹ < bD-(M : ℝ)⁻¹)
    (htau : exteriorTau (((aD+(M : ℝ)⁻¹)+(bD-(M : ℝ)⁻¹))/
      ((bD-(M : ℝ)⁻¹)-(aD+(M : ℝ)⁻¹))) ≤ c0)
    (hc0 : 0 ≤ c0) (hK : 0 ≤ K) (hCs : 0 ≤ Cs)
    (hell : 1 ≤ ell) (hellN : ell ≤ N) (hcut : ell=N*Real.exp (-c0*D))
    (hDM : (D : ℝ) ≤ K*M) (hmu : 0 < mu) (hmu1 : mu ≤ 1)
    (hmuH : mu*(1+Real.log N) ≤ 1) (hTaylor : eta^(4*q)*N^d ≤ 1)
    (hfield : Real.exp (2*exteriorTau (((aD+(M : ℝ)⁻¹)+(bD-(M : ℝ)⁻¹))/
        ((bD-(M : ℝ)⁻¹)-(aD+(M : ℝ)⁻¹)))*M) * (ell^(2-(d : ℝ)))^2 * mu^4 ≤
        mu^2*N^(-(d : ℝ)))
    (hord : (∑ j ∈ Finset.range (D-M), poissonCountWeight (Cs*mu) (M+1+j) *
      ∫ U, ordinaryFineAliasFamilyResponseSquareEnvelope (d := d) (n := M+1+j) (F := D)
        (ordinaryFineAliasTargetSet d D ell N mu) M R q aD bD c0 C a rho eta ell
        (fun t => higherBandTargetScale d t N mu) U ∂fullSpatialPatchDesign d (M+1+j)) ≤ Eord) :
    (∑ j ∈ Finset.range (D-2), poissonCountWeight (Cs*mu) (3+j) *
      ∫ U, completeSourceHigherGeometryEnvelope (d := d) (n := 3+j) (D := D)
        aD bD c0 ell N mu M R q C a rho eta U ∂fullSpatialPatchDesign d (3+j)) ≤
      4*(cardinalGeometryFactorialConstant d q bD C a rho Cs*eta^4*N^(-(d : ℝ))*mu^2 + Eord +
        finePairSaddleAliasFactorialConstant d q aD bD C a rho c0 K (3*Cs) *
          (eta^4*N^(4-(d : ℝ))) *
          poissonCountWeight (finePairSaddleAliasFactorialConstant d q aD bD C a rho c0 K (3*Cs)*mu) (M+1) +
        finePairFieldFactorialConstant d q aD bD C a rho c0 (3*Cs)*eta^4*mu^2*N^(-(d : ℝ))) := by
  have hN := hell.trans hellN
  have had : aD ≤ aD+(M : ℝ)⁻¹ := le_add_of_nonneg_right
    (inv_nonneg.mpr (Nat.cast_nonneg M))
  have hbd : bD-(M : ℝ)⁻¹ ≤ bD := by linarith [inv_nonneg.mpr (Nat.cast_nonneg M : (0 : ℝ) ≤ M)]
  have hbd0 := (haD.trans_le had).le.trans hshrink.le
  let bd := bD - ((↑M)⁻¹)
  have hA :
      (∑ j ∈ Finset.range (D-2), poissonCountWeight (Cs*mu) (3+j) *
        ∫ U, cardinalGeometryEnvelope (d := d) (n := 3+j) (F := D) q bd C a rho eta
          (max 1 (higherBandTargetScale d (3+j) N mu)) U ∂fullSpatialPatchDesign d (3+j)) ≤
        cardinalGeometryFactorialConstant d q bD C a rho Cs * eta^4*N^(-(d : ℝ))*mu^2 := by
    let f := fun r => poissonCountWeight ((3*Cs)*mu) r *
      (cardinalAliasSpatialComponent d r bd a eta (matchedCardinalTargetCutoff d (r-2) N mu) +
        cardinalTaylorSpatialComponent d r q bd C a rho eta)
    have hf (r : ℕ) : 0 ≤ f r := by
      dsimp [f]
      have h := @poissonCountWeight_nonneg _ (by positivity : 0 ≤ (3*Cs)*mu) r
      have hb : 0 ≤ cardinalDefectSquareBudget d r (matchedCardinalTargetCutoff d (r-2) N mu) := by
        have hT : 1 ≤ matchedCardinalTargetCutoff d (r-2) N mu := le_max_left _ _
        have hlog : 0 ≤ 1+Real.log (matchedCardinalTargetCutoff d (r-2) N mu) := by
          bound
        unfold cardinalDefectSquareBudget spatialUnaryIntegralConstant
        positivity
      unfold cardinalAliasSpatialComponent cardinalTaylorSpatialComponent
        cardinalRawAliasCoefficient cardinalRawTaylorCoefficient spatialScaleIntegralConstant
      positivity
    have hmajor : (∑ j ∈ Finset.range (D-2), poissonCountWeight (Cs*mu) (3+j) *
        ∫ U, cardinalGeometryEnvelope (d := d) (n := 3+j) (F := D) q bd C a rho eta
          (max 1 (higherBandTargetScale d (3+j) N mu)) U ∂fullSpatialPatchDesign d (3+j)) ≤
          ∑ j ∈ Finset.range (D-2), f (3+j) := by
      apply Finset.sum_le_sum
      intro j _
      have h := mul_le_mul_of_nonneg_left
        (cardinalGeometryEnvelope_integrable_and_le (d := d) (n := 3+j) (F := D)
          hd (by omega) q bd C a rho eta (T := max 1 (higherBandTargetScale d (3+j) N mu))
            (le_max_left _ _)).2 (poissonCountWeight_nonneg (by positivity : 0 ≤ Cs*mu) (k := 3+j))
      rw [cardinalRawSpatialEnergyBudget_split, higherBandTargetScale_max_eq_matched (by omega)] at h
      rw [higherBandTargetScale_max_eq_matched (by omega)]
      convert h using 1
      try dsimp [f]
      rw [← mul_assoc, poissonCountWeight_mul_pow]
      ring
    apply (hmajor.trans (finite_refined_sum_le_start_two D hf)).trans
    dsimp [f]
    simp_rw [show ∀ j : ℕ, 2+j-2=j from fun j => by omega, mul_add]
    rw [Finset.sum_add_distrib]
    exact (add_le_add
      (finite_cardinal_interpolation_budget_le hbd0 hbd (by omega : 0 < d) ha (by positivity) hN hmu hmuH)
      (finite_cardinal_taylor_budget_le hbd0 hbd d q (D-1) C a rho eta
        (by positivity) (lt_of_lt_of_le zero_lt_one hN) hmu.le hmu1 hTaylor)).trans_eq (by unfold cardinalGeometryFactorialConstant; ring)
  have hP := finite_fine_pair_alias_geometry_budget_le (D := D) hd haD had hbd hshrink htau hc0 hK M q
    C a rho eta ell N Cs mu (lt_of_lt_of_le zero_lt_one hN) hcut hell hellN hDM hCs hmu.le hmu1
  have hF := finite_fine_field_geometry_budget_le (D := D) hd hD haD had hbd hshrink htau M q C a rho eta
    ell N Cs mu (lt_of_lt_of_le zero_lt_one hell) hCs hmu.le hmu1
  have hFconst : 0 ≤ finePairFieldFactorialConstant d q aD bD C a rho c0 (3*Cs) := by
    unfold finePairFieldFactorialConstant fieldTailConstant
    have hPre := finePairUniformSpatialPrefactor_nonneg d q aD bD C a rho c0
    have hP4 := @poissonCountWeight_nonneg _ (by positivity [finePairFieldGeometricBase_nonneg d bD] :
      0 ≤ (3*Cs)*(finePairFieldGeometricBase d bD*2^12)) 4
    positivity
  have hFs := mul_le_mul_of_nonneg_left hfield
    (mul_nonneg hFconst (by positivity : 0 ≤ eta^4))
  let f := fun r => poissonCountWeight (Cs*mu) r *
    ∫ U, ordinaryFineAliasFamilyResponseSquareEnvelope (d := d) (n := r) (F := D)
      (ordinaryFineAliasTargetSet d D ell N mu) M R q aD bD c0 C a rho eta ell
      (fun t => higherBandTargetScale d t N mu) U ∂fullSpatialPatchDesign d r
  have hf (r : ℕ) : 0 ≤ f r := mul_nonneg (poissonCountWeight_nonneg (mul_nonneg hCs hmu.le))
    (integral_nonneg (fun U => ordinaryFineAliasFamilyResponseSquareEnvelope_nonneg _ _ _ _ _ _ _ _ _ _ _ _ _ U))
  have hO := (finite_refined_gated_sum_le_tail D M hf).trans hord
  have heq : (∑ j ∈ Finset.range (D-2), poissonCountWeight (Cs*mu) (3+j) *
      ∫ U, completeSourceHigherGeometryEnvelope (d := d) (n := 3+j) (D := D)
        aD bD c0 ell N mu M R q C a rho eta U ∂fullSpatialPatchDesign d (3+j)) =
      4*((∑ j ∈ Finset.range (D-2), poissonCountWeight (Cs*mu) (3+j) *
        ∫ U, cardinalGeometryEnvelope (d := d) (n := 3+j) (F := D) q (bD-(M : ℝ)⁻¹) C a rho eta
          (max 1 (higherBandTargetScale d (3+j) N mu)) U ∂fullSpatialPatchDesign d (3+j)) +
        (∑ j ∈ Finset.range (D-2), if M<3+j then f (3+j) else 0) +
        (∑ j ∈ Finset.range (D-2), poissonCountWeight (Cs*mu) (3+j) *
          (if M<3+j then ∫ U, finePairAliasGeometryEnvelope (d := d) (n := 3+j)
            (aD+(M : ℝ)⁻¹) (bD-(M : ℝ)⁻¹) ell N M q C a rho eta U ∂fullSpatialPatchDesign d (3+j) else 0)) +
        (∑ j ∈ Finset.range (D-2), poissonCountWeight (Cs*mu) (3+j) *
          ∫ U, fineFieldGeometryEnvelope (d := d) (n := 3+j)
            (aD+(M : ℝ)⁻¹) (bD-(M : ℝ)⁻¹) ell N M q C a rho eta U ∂fullSpatialPatchDesign d (3+j))) := by
    have hInt (j : ℕ) := completeSourceHigherGeometryEnvelope_integral_eq (d := d) (r := 3+j) (D := D)
      hd (by omega) aD bD c0 ell N mu M R q C a rho eta hell hellN
    simp_rw [hInt]
    try dsimp [f]
    have halg (w A B P F : ℝ) : w*(4*(A+B+P+F))=4*(w*A+w*B+w*P+w*F) := by ring
    simp_rw [halg,mul_ite,mul_zero]
    rw [←Finset.mul_sum]
    simp only [Finset.sum_add_distrib]
  linarith
end

section
/-! Actual count-two and exterior factorial blocks of the complete source
geometry. Every constant is fixed before the degrees and count cutoff. -/

set_option backward.isDefEq.respectTransparency false

attribute [local instance] Classical.propDecidable

section
variable (d : ℕ) (Cs Chi : ℝ)

def completeGeometryExteriorConstant : ℝ :=
  max 1 (Cs * (3*(2 : ℝ)^d*Chi^2))

theorem completeGeometryExteriorConstant_pos :
    0 < completeGeometryExteriorConstant d Cs Chi :=
  zero_lt_one.trans_le (le_max_left _ _)

end

theorem completeSourceGeometryEnvelope_exterior_integral_of_three_le {d : ℕ}
    {D M R q n : ℕ} (h3 : 3 ≤ n) (hn : D < n)
    {aD bD c0 ell N mu C a rho eta Chi Bl : ℝ} :
    (∫ U, completeSourceGeometryEnvelope (d := d) D M R q aD bD c0 ell N mu C a rho eta Chi Bl n U
      ∂fullSpatialPatchDesign d n) = (3*(2 : ℝ)^d*Chi^2)^n*eta^4*(Bl+1)^2 := by
  rcases n with _|_|_|n
  · omega
  · omega
  · omega
  · simp only [completeSourceGeometryEnvelope, if_neg (not_le.mpr hn), integral_const,
      fullSpatialPatchDesign_real_univ, smul_eq_mul]
    ring

variable {d : ℕ} (D M R q J : ℕ) (hD : 2 ≤ D)
  (aD bD c0 ell N mu C a rho eta Chi Bl Cs B : ℝ) (hd : 0 < d) (hN : 0 < N) (hCs : 0 ≤ Cs)
  (hmu : 0 ≤ mu)

def completeGeometryRadialConstant (d : ℕ) (B a rho Cs : ℝ) : ℝ :=
  27*Cs^2*B^4*((2*rho+a)/a^2)^4*(2 : ℝ)^d*spatialExponentialConstant d

include hd hN hCs hmu

end

section
/-! Finite full-count energy assembly for the genuine spatial envelope.
The canonical statistical construction supplies the higher block from its
actual cardinal, ordinary alias, pair alias and field integrals. -/

set_option backward.isDefEq.respectTransparency false

section
variable (d q : ℕ) (aD bD B C a rho c0 K Cs Cord : ℝ)

def completeGeometryDefectConstant : ℝ :=
  1+|completeGeometryRadialConstant d B a rho Cs|+
    4*|cardinalGeometryFactorialConstant d q B C a rho Cs|

def completeGeometryFieldConstant : ℝ :=
  1+4*|finePairFieldFactorialConstant d q aD bD C a rho c0 (3*Cs)|

def completeGeometryAliasConstant : ℝ :=
  1+4*|Cord|+4*|finePairSaddleAliasFactorialConstant d q aD bD C a rho c0 K (3*Cs)|

theorem completeGeometryDefectConstant_pos :
    0 < completeGeometryDefectConstant d q B C a rho Cs := by
  unfold completeGeometryDefectConstant
  positivity

theorem completeGeometryFieldConstant_pos :
    0 < completeGeometryFieldConstant d q aD bD C a rho c0 Cs := by
  unfold completeGeometryFieldConstant
  positivity

theorem completeGeometryAliasConstant_pos :
    0 < completeGeometryAliasConstant d q aD bD C a rho c0 K Cs Cord := by
  unfold completeGeometryAliasConstant
  positivity

end

theorem four_component_raw_energy_algebra {mu Pdef Pal Plo A2 Ad Ao Ap Af : ℝ}
    (hmu : 0 ≤ mu) (hPd : 0 ≤ Pdef) (hPal : 0 ≤ Pal) (hPlo : 0 ≤ Plo)
    (hPloPal : Plo ≤ Pal) (hAo : 0 ≤ Ao) (hAp : 0 ≤ Ap) (M : ℕ) :
    A2*Pdef+4*(Ad*Pdef+Ao*Pal*poissonCountWeight (Ao*mu) (M+1)+
      Ap*Plo*poissonCountWeight (Ap*mu) (M+1)+Af*Pdef) ≤
      3*((1+|A2|+4*|Ad|)+(1+4*|Af|))*Pdef+
      3*(1+4*|Ao|+4*|Ap|)*Pal*poissonCountWeight ((1+4*|Ao|+4*|Ap|)*mu) (M+1) := by
  let C6 := 1+4*|Ao|+4*|Ap|
  have hC6 : 0 ≤ C6 := by dsimp [C6]; positivity
  have hAoC : Ao ≤ C6 := by
    dsimp [C6]
    linarith only [le_abs_self Ao,abs_nonneg Ao,abs_nonneg Ap]
  have hApC : Ap ≤ C6 := by
    dsimp [C6]
    linarith only [le_abs_self Ap,abs_nonneg Ao,abs_nonneg Ap]
  have ho := mul_le_mul_of_nonneg_left
    (poissonCountWeight_mono (mul_nonneg hAo hmu)
      (mul_le_mul_of_nonneg_right hAoC hmu) (M+1)) (mul_nonneg hAo hPal)
  have hp := mul_le_mul (mul_le_mul_of_nonneg_left hPloPal hAp)
    (poissonCountWeight_mono (mul_nonneg hAp hmu)
      (mul_le_mul_of_nonneg_right hApC hmu) (M+1)) (poissonCountWeight_nonneg (mul_nonneg hAp hmu))
    (mul_nonneg hAp hPal)
  have hcoef : 4*(Ao+Ap) ≤ 3*C6 := by
    dsimp [C6]
    linarith only [le_abs_self Ao,le_abs_self Ap,abs_nonneg Ao,abs_nonneg Ap]
  have hAli := mul_le_mul_of_nonneg_right hcoef
    (mul_nonneg hPal (poissonCountWeight_nonneg (mul_nonneg hC6 hmu) (k := M+1)))
  have hDef : A2+4*Ad+4*Af ≤ 3*((1+|A2|+4*|Ad|)+(1+4*|Af|)) := by
    linarith only [le_abs_self A2,le_abs_self Ad,le_abs_self Af,
      abs_nonneg A2,abs_nonneg Ad,abs_nonneg Af]
  nlinarith

variable {d : ℕ} (hd : 0 < d) {D M R q : ℕ}

theorem completeSourceGeometryEnvelope_refined_integral {j : ℕ} (hj : 3+j ≤ D) (aD bD c0 ell N mu C a rho eta Chi Bl : ℝ) :
    (∫ U, completeSourceGeometryEnvelope (d := d) D M R q aD bD c0 ell N mu C a rho eta Chi Bl (3+j) U
      ∂fullSpatialPatchDesign d (3+j)) =
      ∫ U, completeSourceHigherGeometryEnvelope (d := d) (n := 3+j) (D := D)
        aD bD c0 ell N mu M R q C a rho eta U ∂fullSpatialPatchDesign d (3+j) := by
  have hcast : 3+j=j+3 := by omega
  rw [hcast] at hj ⊢
  simp only [completeSourceGeometryEnvelope,if_pos hj]

include hd

theorem completeSourceGeometryEnvelope_factorial_from_higher (n : ℕ) (hD : 3 ≤ D)
    {aD bD c0 K ell N mu C a rho eta Chi Bl Cs Cord tau : ℝ}
    (hN : 0 < N) (hCs : 0 ≤ Cs) (hmu : 0 ≤ mu) (hmu1 : mu ≤ 1)
    (hbd : 0 ≤ bD-(M : ℝ)⁻¹) (hbdB : bD-(M : ℝ)⁻¹ ≤ bD)
    (hCord : 0 ≤ Cord)
    (hCal : 0 ≤ finePairSaddleAliasFactorialConstant d q aD bD C a rho c0 K (3*Cs))
    (htau : 0 ≤ tau)
    (hhigher : (∑ j ∈ Finset.range (D-2), poissonCountWeight (Cs*mu) (3+j) *
      ∫ U, completeSourceHigherGeometryEnvelope (d := d) (n := 3+j) (D := D)
        aD bD c0 ell N mu M R q C a rho eta U ∂fullSpatialPatchDesign d (3+j)) ≤
      4*(cardinalGeometryFactorialConstant d q bD C a rho Cs*eta^4*N^(-(d : ℝ))*mu^2 +
        Cord*(eta^4*Real.exp (2*tau*M)*N^(4-(d : ℝ)))*poissonCountWeight (Cord*mu) (M+1) +
        finePairSaddleAliasFactorialConstant d q aD bD C a rho c0 K (3*Cs) *
          (eta^4*N^(4-(d : ℝ))) *
          poissonCountWeight (finePairSaddleAliasFactorialConstant d q aD bD C a rho c0 K (3*Cs)*mu) (M+1) +
        finePairFieldFactorialConstant d q aD bD C a rho c0 (3*Cs)*eta^4*mu^2*N^(-(d : ℝ)))) :
    (∑ r ∈ Finset.range (n+1), poissonCountWeight (Cs*mu) r *
      ∫ U, completeSourceGeometryEnvelope (d := d) D M R q aD bD c0 ell N mu C a rho eta Chi Bl r U
        ∂fullSpatialPatchDesign d r) ≤
      3*(completeGeometryDefectConstant d q bD C a rho Cs+
        completeGeometryFieldConstant d q aD bD C a rho c0 Cs)*eta^4*mu^2*N^(-(d : ℝ)) +
      3*completeGeometryAliasConstant d q aD bD C a rho c0 K Cs Cord*eta^4*
        (Real.exp (2*tau*M)*N^(4-(d : ℝ)))*
          poissonCountWeight (completeGeometryAliasConstant d q aD bD C a rho c0 K Cs Cord*mu) (M+1) +
      Real.exp (completeGeometryExteriorConstant d Cs Chi)*eta^4*(Bl+1)^2*
        poissonCountWeight (completeGeometryExteriorConstant d Cs Chi*mu) (D+1) := by
  let e := fun r => ∫ U, completeSourceGeometryEnvelope (d := d) D M R q aD bD c0 ell N mu C a rho eta Chi Bl r U
    ∂fullSpatialPatchDesign d r
  have he (r : ℕ) : 0 ≤ e r := integral_nonneg
    (fun U => completeSourceGeometryEnvelope_nonneg)
  have hp :
      poissonCountWeight (Cs*mu) 2 *
        (∫ U, completeSourceGeometryEnvelope (d := d) D M R q aD bD c0 ell N mu
          C a rho eta Chi Bl 2 U ∂fullSpatialPatchDesign d 2) ≤
        completeGeometryRadialConstant d bD a rho Cs * eta^4*mu^2*N^(-(d : ℝ)) := by
    apply (mul_le_mul_of_nonneg_left
      (completeSourceGeometryEnvelope_pair_integral_le (d := d) hd hN) (poissonCountWeight_nonneg (mul_nonneg hCs hmu))).trans
    let K := 27*Cs^2*((2*rho+a)/a^2)^4*(2 : ℝ)^d*spatialExponentialConstant d *
      eta^4*mu^2/(N^d)
    have hK : 0 ≤ K := by
      have := spatialExponentialConstant_nonneg d
      positivity
    have h := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hbd hbdB 4) hK
    rw [Real.rpow_neg hN.le, Real.rpow_natCast]
    convert h using 1 <;> simp only [poissonCountWeight, finePairCountTwoSpatialBudget,
      completeGeometryRadialConstant]
      <;> dsimp [K] <;> norm_num only [Nat.factorial, Nat.cast_ofNat] <;> ring
  have ht :
      (∑ j ∈ Finset.range (n+1), poissonCountWeight (Cs*mu) (D+1+j) *
        ∫ U, completeSourceGeometryEnvelope (d := d) D M R q aD bD c0 ell N mu
          C a rho eta Chi Bl (D+1+j) U ∂fullSpatialPatchDesign d (D+1+j)) ≤
        Real.exp (completeGeometryExteriorConstant d Cs Chi) * eta^4*(Bl+1)^2 *
          poissonCountWeight (completeGeometryExteriorConstant d Cs Chi*mu) (D+1) := by
    let B := 3*(2 : ℝ)^d*Chi^2
    let P := eta^4*(Bl+1)^2
    let ch := completeGeometryExteriorConstant d Cs Chi
    have hB : 0 ≤ B := by dsimp [B]; positivity
    have hP : 0 ≤ P := by dsimp [P]; positivity
    have hbase : Cs*B ≤ ch := le_max_right _ _
    have heq (j : ℕ) :
        (∫ U, completeSourceGeometryEnvelope (d := d) D M R q aD bD c0 ell N mu
          C a rho eta Chi Bl (D+1+j) U ∂fullSpatialPatchDesign d (D+1+j)) =
        B^(D+1+j)*P := by
      simpa only [B, P, mul_assoc] using completeSourceGeometryEnvelope_exterior_integral_of_three_le (d := d)
          (by omega) (by omega)
    simp_rw [heq]
    have hterm (j : ℕ) : poissonCountWeight (Cs*mu) (D+1+j) * (B^(D+1+j)*P) =
        P * poissonCountWeight (Cs*B*mu) (D+1+j) := by
      unfold poissonCountWeight
      rw [mul_pow, mul_pow, mul_pow]
      ring
    simp_rw [hterm]
    rw [← Finset.mul_sum]
    apply (mul_le_mul_of_nonneg_left
      (finite_poissonCountWeight_tail_le (by positivity : 0 ≤ Cs*B*mu)) hP).trans
    have h := mul_le_mul (by
        apply Real.exp_le_exp.mpr
        exact (mul_le_of_le_one_right (mul_nonneg hCs hB) hmu1).trans hbase)
      (poissonCountWeight_mono (by positivity : 0 ≤ Cs*B*mu)
        (mul_le_mul_of_nonneg_right hbase hmu) (D+1)) (poissonCountWeight_nonneg (by positivity))
      (Real.exp_pos ch).le
    nlinarith
  have hh : (∑ j ∈ Finset.range (D-2), poissonCountWeight (Cs*mu) (3+j)*e (3+j)) ≤
      4*(cardinalGeometryFactorialConstant d q bD C a rho Cs*eta^4*N^(-(d : ℝ))*mu^2 +
        Cord*(eta^4*Real.exp (2*tau*M)*N^(4-(d : ℝ)))*poissonCountWeight (Cord*mu) (M+1) +
        finePairSaddleAliasFactorialConstant d q aD bD C a rho c0 K (3*Cs) *
          (eta^4*N^(4-(d : ℝ))) *
          poissonCountWeight (finePairSaddleAliasFactorialConstant d q aD bD C a rho c0 K (3*Cs)*mu) (M+1) +
        finePairFieldFactorialConstant d q aD bD C a rho c0 (3*Cs)*eta^4*mu^2*N^(-(d : ℝ))) := by
    apply le_trans (le_of_eq ?_) hhigher
    apply Finset.sum_congr rfl
    intro j hj
    dsimp [e]
    rw [completeSourceGeometryEnvelope_refined_integral (by
      grind)]
  have hblocks := finite_count_energy_from_blocks (mul_nonneg hCs hmu) n D (by omega) he (by simp [e,completeSourceGeometryEnvelope]) (by simp [e,completeSourceGeometryEnvelope]) hp hh ht
  have ha := four_component_raw_energy_algebra hmu
    (by positivity : 0 ≤ eta^4*mu^2*N^(-(d : ℝ)))
    (by positivity : 0 ≤ eta^4*Real.exp (2*tau*M)*N^(4-(d : ℝ)))
    (by positivity : 0 ≤ eta^4*N^(4-(d : ℝ))) (by
        have heone : 1 ≤ Real.exp (2*tau*M) := Real.one_le_exp (by positivity)
        have h := mul_le_mul_of_nonneg_left heone (by positivity : 0 ≤ eta^4*N^(4-(d : ℝ)))
        linarith) hCord hCal M
    (A2 := completeGeometryRadialConstant d bD a rho Cs)
    (Ad := cardinalGeometryFactorialConstant d q bD C a rho Cs)
    (Af := finePairFieldFactorialConstant d q aD bD C a rho c0 (3*Cs))
  apply hblocks.trans
  convert add_le_add_right ha
      (Real.exp (completeGeometryExteriorConstant d Cs Chi)*eta^4*(Bl+1)^2*
        poissonCountWeight (completeGeometryExteriorConstant d Cs Chi*mu) (D+1)) using 1 <;> (try dsimp [e,completeGeometryDefectConstant,completeGeometryFieldConstant,completeGeometryAliasConstant]) <;> ring
end

end NearlyMinimax
