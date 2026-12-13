module

public import HypoellipticAleksandrov.Parabolic.LocalHarnackEndpoint
public import HypoellipticAleksandrov.Parabolic.SourceLevelGrowth

/-!
# Carrier-local source-aware parabolic Harnack estimate

This module combines the source density, level-growth, peak-selection,
and forward-propagation interfaces on one compact carrier.
-/

@[expose] public noncomputable section

namespace HypoellipticAleksandrov.Parabolic

open Filter MeasureTheory Set

section
variable {d : ℕ}

private theorem parabolicLpNormOn_abs F
    S (hF : AEStronglyMeasurable F (volume.restrict S)) :
    parabolicLpNormOn d (fun z ↦ |F z|) S = parabolicLpNormOn d F S := by
  apply congrArg ENNReal.toReal
  apply eLpNorm_congr_enorm_ae hF.norm hF
  filter_upwards [] with z
  simp

section
variable {B : CoefficientField d} {F q : TimeVelocity d → ℝ} {V : Set (TimeVelocity d)}

private theorem supersolution_of_equation_abs
    (heq : ∀ z ∈ V, parabolicOperator B q z = F z) :
    IsParabolicSupersolutionOn B (fun z ↦ -|F z|) q V := by
  intro z hz
  rw [heq z hz]
  exact neg_abs_le (F z)

private theorem equation_add_const {e}
    (heq : ∀ z ∈ V, parabolicOperator B q z = F z) :
    ∀ z ∈ V, parabolicOperator B (fun y ↦ q y + e) z = F z := by
  intro z hz
  rw [parabolicOperator_add_const, heq z hz]

end

end

/-- A source-aware positive local parabolic Harnack estimate on one compact carrier. -/
theorem exists_source_local_parabolic_harnack_positive
    d (hd : 1 ≤ d) lam (hlam : 0 < lam)
    Lam (hlamLam : lam ≤ Lam) :
    ∃ hBox C, 0 < hBox ∧ hBox ≤ 1 ∧ 0 < C ∧
      ∀ K U B
        q F,
        IsCompact K → K ⊆ U → IsOpen U →
        parabolicClosedBox 2 2 0 0 ⊆ K →
        IsContinuousCoefficientOn B U → ContDiffOn Real 2 q U →
        ContinuousOn F U → IsNonnegativeOn q K →
        HasLowerEllipticityOn lam B K → HasUpperEllipticityOn Lam B K →
        (∀ x ∈ K, parabolicOperator B q x = F x) →
        0 < q (4, 0) →
        ∀ j v,
          v ∈ velocityCube 0 1 →
          hBox * q (4, 0) ≤
            q (localHarnackTerminalApprox j, v) +
              C * parabolicLpNormOn d F K := by
  have hd' : 0 < d := by omega
  obtain ⟨delta, hdelta, m, hm, CP, hCP, hprop⟩ :=
    exists_forward_propagation_source_constants d hd' lam Lam (1 / 2)
      hlam hlamLam (by norm_num) (by norm_num)
  let gStar : ℝ := 1 - 1 / (4 * (2 : ℝ) ^ m)
  have hpow1 : 1 ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num)
  have hden0 : 0 < 4 * (2 : ℝ) ^ m := mul_pos (by norm_num) (pow_pos (by norm_num) _)
  have hgStar1 : gStar < 1 := sub_lt_self 1 (div_pos (by norm_num) hden0)
  have hratio_id :
      (2 - gStar) / (2 * (1 - gStar)) = 2 * (2 : ℝ) ^ m + 1 / 2 := by
    dsimp [gStar]
    field_simp [hden0.ne']
    ring
  obtain ⟨rho, hrho0, hrho1, CStar, hCStar, hdtpStar⟩ :=
    exists_sourceDensityToPoint_near_one d hd' lam hlam Lam hlamLam
      gStar (sub_pos.mpr ((div_lt_one₀ hden0).mpr (by nlinarith))) hgStar1
  let beta : ℝ := 1 - rho
  have honeSubBeta : 1 - beta = rho := by ring
  let kappaLG : ℝ := CStar / (1 - gStar)
  have hkappaLG0 : 0 < kappaLG := div_pos hCStar (sub_pos.mpr hgStar1)
  let aPeak : ℝ := (2 : ℝ) ^ m + 1 / 2
  have haPeak : 0 < aPeak := by positivity
  let H : ℝ := 1 + 2 * kappaLG / aPeak
  have hH : 0 < H := by positivity
  obtain ⟨gBeta, Cbeta, hgBeta0, _hgBeta1, hCbeta, hdtpBeta⟩ :=
    exists_sourceDensityToPoint_positive d hd' lam hlam Lam hlamLam beta (sub_pos.mpr hrho1) (sub_lt_self 1 hrho0)
  let p : ℝ := (d : ℝ) / ((d : ℝ) + 1)
  let c : ℝ := delta * (1 / 8 : ℝ) ^ m * (gBeta / 2)
  let hBox : ℝ := min 1 c
  have hhBox0 : 0 < hBox := lt_min (by norm_num) (by positivity)
  have hhBox1 : hBox ≤ 1 := min_le_left _ _
  let C : ℝ := H + Cbeta + CP * (2 : ℝ) ^ p
  have hC : 0 < C := by positivity
  refine ⟨hBox, C, hhBox0, hhBox1, hC, ?_⟩
  intro K U B q F hKcompact hKU hU hworkClosed hB hq hF hqnonneg hlowerK hupperK
    heqK hsourcePos j v hv
  let A : ℝ := parabolicLpNormOn d F K
  let G := fun z ↦ |F z|
  have hA : 0 ≤ A := ENNReal.toReal_nonneg
  have hG : ContinuousOn G U := hF.abs
  have hworkOpen : IsOpen (parabolicBox 2 2 (0 : ℝ) (0 : PDE.Vec d)) :=
    isOpen_parabolicBox 2 2 0 0
  have hworkOpenK :=
    parabolicBox_subset_closed.trans hworkClosed
  have hsourceMem : (4, (0 : PDE.Vec d)) ∈ parabolicBox 2 2 (0 : ℝ) (0 : PDE.Vec d) := by norm_num
  obtain ⟨t1, v1, r0, hpeakPoint, hr0eq, _hpeakMax, hr0lt, hweight, hu1,
    hpeakNested⟩ := exists_weighted_backward_peak m hm q (hq.continuousOn.mono
      (backwardParabolicClosedBox_one_four_subset_normalizedOpenBox.trans hworkOpenK |>.trans hKU)) hsourcePos
  let s : ℝ := (1 - r0) / 2
  let u1 : ℝ := q (t1, v1)
  let M : ℝ := (2 : ℝ) ^ m * u1
  let tBase : ℝ := t1 - s ^ 2
  have hr0nonneg : 0 ≤ r0 := by
    rw [hr0eq, backwardParabolicRadius]
    simp
  have hs : 0 < s := selected_backward_radius_pos hr0lt
  have hsOne : s ≤ 1 := by
    dsimp [s]
    linarith
  have hspow : s ^ p ≤ 1 := Real.rpow_le_one hs.le hsOne (by positivity)
  have hu1' : 0 < u1 := hu1
  have hbasePow : (1 - r0) ^ m ≤ 1 := by
    apply pow_le_one₀
    · linarith
    · linarith
  have hweightToU1 : q (4, 0) ≤ u1 := by
    calc
      q (4, 0) ≤ (1 - r0) ^ m * u1 := hweight
      _ ≤ 1 * u1 := mul_le_mul_of_nonneg_right hbasePow hu1'.le
      _ = u1 := one_mul _
  have hclosedSmall : parabolicClosedBox 1 s tBase v1 ⊆ K := by
    intro z hz
    apply hworkOpenK
    rw [← backwardParabolicClosedBox_eq_parabolicClosedBox s t1 v1] at hz
    exact selected_backwardParabolicClosedBox_subset_normalizedOpenBox hpeakPoint hr0eq hr0lt hz
  have hopenSmall :=
    parabolicBox_subset_closed.trans hclosedSmall
  have hclosedSmallU := hclosedSmall.trans hKU
  have hopenSmallU := hopenSmall.trans hKU
  have hnormSmall : parabolicLpNormOn d G (parabolicBox 1 s tBase v1) ≤ A := by
    calc
      parabolicLpNormOn d G (parabolicBox 1 s tBase v1) ≤ parabolicLpNormOn d G K :=
        parabolicLpNormOn_mono_of_continuousOn hG hKU hKcompact Subset.rfl hopenSmall
      _ = A := parabolicLpNormOn_abs F K
          ((hF.mono hKU).aestronglyMeasurable hKcompact.measurableSet)
  suffices hhighCase : H * A < q (4, 0) →
      hBox * q (4, 0) ≤
        q (localHarnackTerminalApprox j, v) + C * parabolicLpNormOn d F K by
    by_cases hhigh : H * A < q (4, 0)
    · exact hhighCase hhigh
    · have htargetK :=
        hworkOpenK (localHarnackTerminalApprox_mem_normalizedOpenBox j hv)
      have htargetNonneg := hqnonneg _ htargetK
      have hsourceBound := le_of_not_gt hhigh
      have hHC : H ≤ C := by
        have hCPpow : 0 ≤ CP * (2 : ℝ) ^ p :=
          mul_nonneg hCP.le (Real.rpow_nonneg (by norm_num) _)
        exact (le_add_of_nonneg_right hCbeta).trans (le_add_of_nonneg_right hCPpow)
      have hCA := mul_le_mul_of_nonneg_right hHC hA
      calc
        hBox * q (4, 0) ≤ hBox * (H * A) :=
          mul_le_mul_of_nonneg_left hsourceBound hhBox0.le
        _ ≤ H * A := by nlinarith [hH, hA]
        _ ≤ C * A := hCA
        _ ≤ q (localHarnackTerminalApprox j, v) + C * A :=
          le_add_of_nonneg_left htargetNonneg
  intro hhigh
  have hhighDensity : beta * (volume
      (parabolicBox 1 s tBase v1)).toReal ≤
      (volume
        (parabolicBox 1 s tBase v1 ∩ {z | u1 / 2 ≤ q z})).toReal := by
    by_contra hnot
    have hLow := by
      let eps := u1 / 2
      let Q := parabolicBox 1 s tBase v1
      let L := Q ∩ {z | q z < eps}
      let H := Q ∩ {z | eps ≤ q z}
      have hL : MeasurableSet L := by
        exact ((hq.continuousOn.mono hopenSmallU).isOpen_inter_preimage (isOpen_parabolicBox 1 s tBase v1)
          isOpen_Iio).measurableSet
      have hQfinite : volume Q ≠ ⊤ :=
        ne_top_of_le_ne_top (isCompact_parabolicClosedBox 1 s tBase v1).measure_ne_top
          (measure_mono parabolicBox_subset_closed)
      have hinter : Q ∩ L = L := inter_eq_right.mpr (fun _ hz ↦ hz.1)
      have hdiff : Q \ L = H := by
        ext z
        simp only [L, H, Set.mem_diff, Set.mem_inter_iff, Set.mem_setOf_eq]
        constructor
        · rintro ⟨hzQ, hzL⟩
          exact ⟨hzQ, le_of_not_gt fun hlt ↦ hzL ⟨hzQ, hlt⟩⟩
        · rintro ⟨hzQ, hqz⟩
          refine ⟨hzQ, ?_⟩
          rintro ⟨_, hlt⟩
          exact (not_lt_of_ge hqz) hlt
      have hdecomp : (volume L).toReal + (volume H).toReal = (volume Q).toReal := by
        simpa [Measure.real, hinter, hdiff] using
          (measureReal_inter_add_diff hL hQfinite)
      have hhigh := lt_of_not_ge hnot
      have hlow : (1 - beta) * (volume Q).toReal < (volume L).toReal := by
        nlinarith
      have htargetFinite : volume
          (Q ∩ {z | q z ≤ eps}) ≠ ⊤ :=
        ne_top_of_le_ne_top hQfinite (measure_mono fun _ hz ↦ hz.1)
      refine hlow.le.trans (ENNReal.toReal_mono htargetFinite (measure_mono ?_))
      intro z hz
      exact ⟨hz.1, (show q z < eps from hz.2).le⟩
    rw [honeSubBeta] at hLow
    have hgrowth := source_level_growth_of_low_set_density hdtpStar hs hu1' hgStar1
      U B F q hU hclosedSmallU hB hq hF
      (hlowerK.mono hopenSmall) (hupperK.mono hopenSmall)
      (fun z hz ↦ heqK z (hopenSmall hz)) (by
        intro z hz
        change q z ≤ (2 : ℝ) ^ m * q (t1, v1)
        rw [← backwardParabolicClosedBox_eq_parabolicClosedBox s t1 v1] at hz
        exact hpeakNested z hz) (by
        dsimp [u1, tBase]
        apply le_of_eq
        congr 1
        ring_nf) hLow
    have hgrowth' : aPeak * u1 ≤ kappaLG * s ^ p *
        parabolicLpNormOn d F (parabolicBox 1 s tBase v1) := by
      rw [hratio_id] at hgrowth
      have hgrowth'' : (2 * (2 : ℝ) ^ m + 1 / 2) * u1 ≤
          (2 : ℝ) ^ m * u1 + kappaLG * s ^ p *
            parabolicLpNormOn d F (parabolicBox 1 s tBase v1) := by
        simpa only [M, kappaLG, p, mul_comm] using hgrowth
      calc
        aPeak * u1 = (2 * (2 : ℝ) ^ m + 1 / 2) * u1 - (2 : ℝ) ^ m * u1 := by
          dsimp [aPeak]
          ring
        _ ≤ kappaLG * s ^ p * parabolicLpNormOn d F (parabolicBox 1 s tBase v1) := by
          linarith only [hgrowth'']
    have hnormSmallF : parabolicLpNormOn d F (parabolicBox 1 s tBase v1) ≤ A := by
      rw [← parabolicLpNormOn_abs F (parabolicBox 1 s tBase v1)
        ((hF.mono hopenSmallU).aestronglyMeasurable
          (isOpen_parabolicBox 1 s tBase v1).measurableSet)]
      exact hnormSmall
    have hmain : aPeak * u1 ≤ kappaLG * A := by
      calc
        aPeak * u1 ≤ kappaLG * s ^ p *
            parabolicLpNormOn d F (parabolicBox 1 s tBase v1) := hgrowth'
        _ ≤ kappaLG * A := by
          have hterm := by
            calc
              s ^ p * parabolicLpNormOn d F (parabolicBox 1 s tBase v1) ≤
                  1 * parabolicLpNormOn d F (parabolicBox 1 s tBase v1) := by
                exact mul_le_mul_of_nonneg_right hspow ENNReal.toReal_nonneg
              _ ≤ A := by simpa using hnormSmallF
          simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hterm hkappaLG0.le
    by_cases hAzero : A = 0
    · refine (not_le_of_gt (mul_pos haPeak hu1')) ?_
      calc
        aPeak * u1 ≤ kappaLG * A := hmain
        _ = 0 := by rw [hAzero, mul_zero]
    · have hApos := lt_of_le_of_ne hA (Ne.symm hAzero)
      have hstrict := by
        have hAH : aPeak * H = aPeak + 2 * kappaLG := by
          dsimp [H]
          field_simp [haPeak.ne']
        have hAHlt : kappaLG < aPeak * H := by
          linarith
        simpa only [mul_assoc] using mul_lt_mul_of_pos_right hAHlt hApos
      refine (not_lt_of_ge hmain) (hstrict.trans ?_)
      simpa only [mul_assoc] using mul_lt_mul_of_pos_left (hhigh.trans_le hweightToU1) haPeak
  have hseed := hdtpBeta.scaled hs (by linarith : 0 < u1 / 2)
    U B G q hU hclosedSmallU hB hq hG
    (hqnonneg.mono hopenSmall) (fun z _ ↦ abs_nonneg (F z))
    (hlowerK.mono hopenSmall) (hupperK.mono hopenSmall)
    (supersolution_of_equation_abs fun z hz ↦ heqK z (hopenSmall hz)) hhighDensity
  let ell : ℝ := (u1 / 2) * gBeta
  let eD : ℝ := Cbeta * A
  have hell : 0 < ell := by positivity
  have hseedAdd : ∀ w ∈ velocityClosedCube v1 (s / 2),
      ell ≤ q (t1, w) + eD := by
    intro w hw
    have hpoint := hseed w hw
    have htime : tBase + s ^ 2 = t1 := by ring
    rw [htime] at hpoint
    have hterm : Cbeta * s ^ p * parabolicLpNormOn d G (parabolicBox 1 s tBase v1) ≤ eD := by
      have hinner := by
        calc
          s ^ p * parabolicLpNormOn d G (parabolicBox 1 s tBase v1) ≤
              1 * parabolicLpNormOn d G (parabolicBox 1 s tBase v1) :=
            mul_le_mul_of_nonneg_right hspow ENNReal.toReal_nonneg
          _ ≤ A := by simpa using hnormSmall
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hinner hCbeta
    exact hpoint.trans (by simpa only [add_comm] using add_le_add_left hterm (q (t1, w)))
  obtain ⟨htauLower, htauUpper, hwidth, hbase, htarget, hcorridor⟩ :=
    selected_localHarnack_corridor hpeakPoint hr0eq hr0lt hv
  let tau : ℝ := selectedLocalHarnackForwardTime t1 j
  let lower : PDE.Vec d := localHarnackCorridorLower v1 v
  let upper : PDE.Vec d := localHarnackCorridorUpper v1 v
  let UHat : Set (TimeVelocity d) := localHarnackCorridorNeighborhood t1
  let BHat : CoefficientField d := pullbackCoefficient B t1 0 1
  let qHat := pullbackScalar (fun z ↦ q z + eD) t1 0 1
  let GHat := pullbackScalar G t1 0 1
  have hUHat : IsOpen UHat := hworkOpen.preimage (contDiff_parabolicAffine t1 0 1).continuous
  have hmapHat : MapsTo (parabolicAffine t1 0 1) UHat
      (parabolicBox 2 2 0 0) := fun _ hz ↦ hz
  have hmapHatU : MapsTo (parabolicAffine t1 0 1) UHat U :=
    fun z hz ↦ hKU (hworkOpenK (hmapHat hz))
  have hcorridor' := hcorridor
  have hrect : parabolicRectangle tau lower upper ⊆ UHat := by
    intro z hz
    apply hcorridor'
    rcases hz with ⟨ht, hw⟩
    exact ⟨⟨ht.1.le, ht.2.le⟩, fun i ↦ ⟨(hw i).1.le, (hw i).2.le⟩⟩
  have hrectWork : MapsTo (parabolicAffine t1 0 1)
      (parabolicRectangle tau lower upper) (parabolicBox 2 2 0 0) :=
    fun _ hz ↦ hmapHat (hrect hz)
  have hrectK : MapsTo (parabolicAffine t1 0 1)
      (parabolicRectangle tau lower upper) K := fun _ hz ↦ hworkOpenK (hrectWork hz)
  have hBHat := hB.pullback hmapHatU
  have hGHat := hG.comp (contDiff_parabolicAffine t1 0 1).continuous.continuousOn hmapHatU
  have hpropOut := hprop 2 BHat v1 lower upper tau UHat GHat qHat
    ((1 - r0) / 8) ell tau v (by norm_num) (by norm_num)
    (by norm_num; exact htauLower) (by norm_num; exact htauUpper)
    (by
      intro i
      rcases hwidth i with ⟨hleft, hright⟩
      constructor
      · norm_num
        exact hleft
      · norm_num
        linarith)
    (by
      intro i
      rcases hbase i with ⟨hleft, hright⟩
      constructor
      · norm_num
        exact hleft
      · norm_num
        exact hright)
    hUHat hcorridor' hBHat (ContDiffOn.pullbackScalar (hq.add contDiffOn_const) hmapHatU) hGHat (by
      intro z hz
      exact add_nonneg (hqnonneg _ (hrectK hz)) (by positivity)) (hlowerK.pullback hrectK) (hupperK.pullback hrectK) (by
      intro z _
      exact abs_nonneg _)
    (by
      dsimp [BHat, qHat, GHat]
      simpa using IsParabolicSupersolutionOn.pullback
        hworkOpen ((hq.add contDiffOn_const).mono (hworkOpenK.trans hKU))
        (supersolution_of_equation_abs (equation_add_const fun z hz ↦ heqK z (hworkOpenK hz))) hrectWork) (by linarith) (by linarith) hell (by
      intro w _hwRect hwCube
      have hpoint := hseedAdd w (by
        intro i
        have hradius : ((1 - r0) / 8) * 2 = ((1 - r0) / 2) / 2 := by ring
        rw [← hradius]
        exact (hwCube i).le)
      dsimp [qHat, pullbackScalar_apply, parabolicAffine]
      simpa using hpoint) (by norm_num; exact htauLower) le_rfl
    (by norm_num; exact htarget)
  have htargetEval : qHat (tau, v) = q (localHarnackTerminalApprox j, v) + eD := by
    dsimp [qHat, pullbackScalar_apply, tau, parabolicAffine]
    simpa using congrArg (fun t ↦ q (t, v) + eD) (selectedLocalHarnackForwardTime_eq j)
  rw [htargetEval] at hpropOut
  have himageK : parabolicAffine t1 0 1 ''
      parabolicRectangle tau lower upper ⊆ K := by
    rintro z ⟨w, hw, rfl⟩
    exact hrectK hw
  have hnormHat := by
    calc
      parabolicLpNormOn d GHat (parabolicRectangle tau lower upper) =
          (1 : ℝ) ^ p * parabolicLpNormOn d G
            (parabolicAffine t1 0 1 '' parabolicRectangle tau lower upper) := by
        simpa [GHat, pullbackScalar, Function.comp_def] using
          (parabolicLpNormOn_pullback t1 0 (by norm_num : (0 : ℝ) < 1)
            G (parabolicRectangle tau lower upper))
      _ = parabolicLpNormOn d G
            (parabolicAffine t1 0 1 '' parabolicRectangle tau lower upper) := by simp
      _ ≤ parabolicLpNormOn d G K :=
        parabolicLpNormOn_mono_of_continuousOn hG hKU hKcompact Subset.rfl himageK
      _ = A := parabolicLpNormOn_abs F K
          ((hF.mono hKU).aestronglyMeasurable hKcompact.measurableSet)
  have hweight' := hweight
  have hfactor : hBox * q (4, 0) ≤
      delta * ((1 - r0) / 8) ^ m * ell := by
    have hh : hBox ≤ c := min_le_right _ _
    have hscale : ((1 - r0) / 8) * 8 = 1 - r0 := by ring
    have hpowEq : (1 - r0) ^ m = (8 : ℝ) ^ m * ((1 - r0) / 8) ^ m := by
      rw [← hscale, mul_pow]
      ring
    have hpowCancel : (1 / 8 : ℝ) ^ m * 8 ^ m = 1 := by simp
    calc
      hBox * q (4, 0) ≤ hBox * ((1 - r0) ^ m * u1) :=
        mul_le_mul_of_nonneg_left hweight' hhBox0.le
      _ ≤ c * ((1 - r0) ^ m * u1) :=
        mul_le_mul_of_nonneg_right hh (mul_nonneg (pow_nonneg (by linarith) _) hu1'.le)
      _ = delta * ((1 - r0) / 8) ^ m * ell := by
        rw [hpowEq]
        calc
          delta * (1 / 8 : ℝ) ^ m * (gBeta / 2) *
              (8 ^ m * ((1 - r0) / 8) ^ m * u1) =
              delta * (gBeta / 2) * ((1 / 8 : ℝ) ^ m * 8 ^ m) *
                ((1 - r0) / 8) ^ m * u1 := by ring
          _ = delta * ((1 - r0) / 8) ^ m * ((u1 / 2) * gBeta) := by
            rw [hpowCancel]
            ring
  have hpropBound : delta * ((1 - r0) / 8) ^ m * ell ≤
        q (localHarnackTerminalApprox j, v) + (Cbeta + CP * (2 : ℝ) ^ p) * A := by
      have herror : CP * (2 : ℝ) ^ p * parabolicLpNormOn d GHat
          (parabolicRectangle tau lower upper) ≤ CP * (2 : ℝ) ^ p * A := by
        gcongr
      calc
        delta * ((1 - r0) / 8) ^ m * ell ≤
            q (localHarnackTerminalApprox j, v) + eD + CP * (2 : ℝ) ^ p *
              parabolicLpNormOn d GHat (parabolicRectangle tau lower upper) := hpropOut.le
        _ ≤ q (localHarnackTerminalApprox j, v) + eD + CP * (2 : ℝ) ^ p * A :=
          by gcongr
        _ = q (localHarnackTerminalApprox j, v) + (Cbeta + CP * (2 : ℝ) ^ p) * A := by
          ring
  calc
    hBox * q (4, 0) ≤ delta * ((1 - r0) / 8) ^ m * ell := hfactor
    _ ≤ q (localHarnackTerminalApprox j, v) + (Cbeta + CP * (2 : ℝ) ^ p) * A := hpropBound
    _ ≤ q (localHarnackTerminalApprox j, v) + C * A := by
      have hsmallC : Cbeta + CP * (2 : ℝ) ^ p ≤ C := by
        calc
          Cbeta + CP * (2 : ℝ) ^ p = 0 + (Cbeta + CP * (2 : ℝ) ^ p) := by ring
          _ ≤ H + (Cbeta + CP * (2 : ℝ) ^ p) := by
            gcongr
          _ = H + Cbeta + CP * (2 : ℝ) ^ p := by ring
      simpa using
        add_le_add_left (mul_le_mul_of_nonneg_right hsmallC hA)
          (q (localHarnackTerminalApprox j, v))

/-!
# Terminal endpoint for the source-aware local parabolic Harnack estimate

This module removes strict source positivity from the one-carrier
source-aware estimate by constant perturbation and terminal-face continuity.
-/

/-!
# Physical scaling for the source-aware local parabolic Harnack estimate

This module transports the normalized one-box estimate to every positive
physical radius, retaining its compact carrier and raw inhomogeneous source.
-/

section
variable {d : ℕ}

private def parabolicAffineHomeomorph (t0 : ℝ) (v0 : PDE.Vec d) (s : ℝ) (hs : 0 < s) :
    TimeVelocity d ≃ₜ TimeVelocity d where
  toEquiv :=
    { toFun := parabolicAffine t0 v0 s
      invFun := fun z ↦ ((z.1 - t0) / s ^ 2, s⁻¹ • (z.2 - v0))
      left_inv := by
        intro z
        apply Prod.ext
        · change (t0 + s ^ 2 * z.1 - t0) / s ^ 2 = z.1
          field_simp [hs.ne']; ring
        · ext i
          change s⁻¹ * (v0 i + s * z.2 i - v0 i) = z.2 i
          field_simp [hs.ne']; ring
      right_inv := by
        rintro ⟨t, v⟩
        apply Prod.ext
        · change t0 + s ^ 2 * ((t - t0) / s ^ 2) = t
          field_simp [hs.ne']; ring
        · ext i
          change v0 i + s * (s⁻¹ * (v i - v0 i)) = v i
          field_simp [hs.ne']; ring }
  continuous_toFun := (contDiff_infty_parabolicAffine t0 v0 s).continuous
  continuous_invFun := by
    fun_prop

section
variable {r : ℝ} {v v0 : PDE.Vec d} (hr : 0 < r)
include hr

private theorem physical_target_from_normalized_velocity :
    v0 + (r / 2) • ((2 / r) • (v - v0)) = v := by
  ext i
  change v0 i + r / 2 * (2 / r * (v i - v0 i)) = v i
  field_simp [hr.ne']
  ring

end

end

/-- The normalized source-aware local Harnack estimate at every positive
physical radius, with the same constants and physical source norm. -/
theorem exists_source_local_parabolic_harnack
    d (hd : 1 <= d) lam (hlam : 0 < lam)
    Lam (hlamLam : lam <= Lam) :
    ∃ hBox C, 0 < hBox ∧ hBox <= 1 ∧ 0 < C ∧
      ∀ K U B
        q F t0 v0 r,
        0 < r -> IsCompact K -> K ⊆ U -> IsOpen U ->
        parabolicClosedBox 2 r (t0 - r ^ 2) v0 ⊆ K ->
        IsContinuousCoefficientOn B U -> ContDiffOn Real 2 q U ->
        ContinuousOn F U -> IsNonnegativeOn q K ->
        HasLowerEllipticityOn lam B K -> HasUpperEllipticityOn Lam B K ->
        (∀ x ∈ K, parabolicOperator B q x = F x) ->
        ∀ v : PDE.Vec d, v ∈ velocityCube v0 (r / 2) ->
          hBox * q (t0, v0) <= q (t0 + r ^ 2, v) +
            C * r ^ (d / ((d : Real) + 1)) *
              parabolicLpNormOn d F K := by
  obtain ⟨hBox, C, hhBox0, hhBox1, hC, hpositive⟩ :=
    exists_source_local_parabolic_harnack_positive d hd lam hlam Lam hlamLam
  have hnormalized : ∀ K U B q F, IsCompact K → K ⊆ U → IsOpen U → parabolicClosedBox 2 2 0 0 ⊆ K → IsContinuousCoefficientOn B U → ContDiffOn Real 2 q U → ContinuousOn F U → IsNonnegativeOn q K → HasLowerEllipticityOn lam B K → HasUpperEllipticityOn Lam B K → (∀ x ∈ K, parabolicOperator B q x = F x) → ∀ v, v ∈ velocityCube 0 1 → hBox * q (4, 0) ≤ q (8, v) + C * parabolicLpNormOn d F K := by
    intro K U B q F hK hKU hU hbox hB hq hF hnonneg hlower hupper heq v hv
    have hqClosed :=
      hq.continuousOn.mono (hbox.trans hKU)
    apply le_of_forall_pos_le_add
    intro eps heps
    have hstrictEps : 0 < q (4, 0) + eps :=
      add_pos_of_nonneg_of_pos (hnonneg _ (hbox (by norm_num))) heps
    have tendsto_localHarnackTerminalApprox :
      Tendsto (fun j => q (localHarnackTerminalApprox j, v)) atTop
      (_root_.nhds (q (8, v))) := by
      let K : Set (TimeVelocity d) := parabolicClosedBox 2 2 0 0
      let zj := fun j => (localHarnackTerminalApprox j, v)
      have hzj :=
        HypoellipticAleksandrov.Parabolic.tendsto_localHarnackTerminalApprox.prodMk_nhds
          (tendsto_const_nhds : Tendsto (fun _ : ℕ => v) atTop (_root_.nhds v))
      have hzjWithin :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within zj hzj
          (Eventually.of_forall (by
            intro j
            have hj := localHarnackTerminalApprox_mem_normalizedOpenBox j hv
            rw [mem_parabolicBox_iff] at hj
            rw [mem_parabolicClosedBox_iff]
            exact ⟨hj.1.le, hj.2.1.le, fun i => (hj.2.2 i).le⟩))
      have hterminal : (8, v) ∈ parabolicClosedBox 2 2 0 0 := by
        rw [mem_parabolicClosedBox_iff]
        refine ⟨by norm_num, by norm_num, ?_⟩
        intro i
        have hvi := hv i
        exact hvi.le.trans (by norm_num : (1 : ℝ) ≤ 2)
      exact (hqClosed (8, v) hterminal).tendsto.comp hzjWithin
    have hlimitEps := le_of_tendsto_of_tendsto'
        tendsto_const_nhds
        (((tendsto_localHarnackTerminalApprox).add
          (tendsto_const_nhds : Tendsto (fun _ => eps) atTop (_root_.nhds eps))).add
          tendsto_const_nhds)
        (fun j => hpositive K U B (q · + eps) F hK hKU hU hbox hB
          (hq.add contDiffOn_const) hF
          (fun z hz => add_nonneg (hnonneg z hz) heps.le) hlower hupper
          (fun z hz => by rw [parabolicOperator_add_const, heq z hz]) hstrictEps j v hv)
    calc
      hBox * q (4, 0) ≤ hBox * (q (4, 0) + eps) := by
        gcongr
        linarith
      _ ≤ q (8, v) + C * parabolicLpNormOn d F K + eps := by
        linarith
  refine ⟨hBox, C, hhBox0, hhBox1, hC, ?_⟩
  intro K U B q F t0 v0 r hr hK hKU hU hbox hB hq hF hnonneg hlower hupper heq v hv
  let s := r / 2
  let a := parabolicAffine (t0 - r ^ 2) v0 s
  let KHat := a ⁻¹' K
  let UHat := a ⁻¹' U
  let BHat := pullbackCoefficient B (t0 - r ^ 2) v0 s
  let qHat := pullbackScalar q (t0 - r ^ 2) v0 s
  let FHat := fun z ↦ s ^ 2 * F (a z)
  have hs : 0 < s := by positivity
  have hmapK : MapsTo a KHat K := mapsTo_preimage _ _
  have hmapU : MapsTo a UHat U := mapsTo_preimage _ _
  have hKHat :=
    (parabolicAffineHomeomorph (t0 - r ^ 2) v0 s hs).isCompact_preimage.mpr hK
  have hUHat := hU.preimage (contDiff_infty_parabolicAffine (t0 - r ^ 2) v0 s).continuous
  let w := (2 / r) • (v - v0)
  have hnormalizedOut := hnormalized KHat UHat BHat qHat FHat hKHat (Set.preimage_mono hKU) hUHat (by
    intro z hz
    apply hbox
    have hz' : z ∈ parabolicAffine (t0 - r ^ 2) v0 (r / 2) ⁻¹'
        parabolicClosedBox 2 r (t0 - r ^ 2) v0 := by
      rw [parabolicAffine_preimage_localHarnackClosedBox hr]
      exact hz
    exact hz')
    (hB.pullback hmapU) (ContDiffOn.pullbackScalar hq hmapU) (continuousOn_const.mul
      (hF.comp (contDiff_infty_parabolicAffine (t0 - r ^ 2) v0 s).continuous.continuousOn hmapU)) (hnonneg.pullbackScalar hmapK) (hlower.pullback hmapK) (hupper.pullback hmapK) (by
      intro z hz
      have hzU := hKU (hmapK hz)
      rw [parabolicOperator_pullbackScalar
        (contDiffAt_of_contDiffOn_of_isOpen hU hq (hmapU hzU))]
      rw [heq (a z) (hmapK hz)]) w (show (2 / r) • (v - v0) ∈ velocityCube 0 1 from by
          intro i
          have hvi := hv i
          have hscale : 0 < 2 / r := div_pos (by norm_num) hr
          simp only [Pi.smul_apply, Pi.sub_apply, Pi.zero_apply, smul_eq_mul, sub_zero]
          rw [abs_mul, abs_of_pos hscale]
          calc
            2 / r * |v i - v0 i| < 2 / r * (r / 2) :=
              mul_lt_mul_of_pos_left hvi hscale
            _ = 1 := by field_simp [hr.ne'])
  have hsource : qHat (4, 0) = q (t0, v0) := by
    dsimp [qHat, s]
    simp
  have hterminal : qHat (8, w) = q (t0 + r ^ 2, v) := by
    dsimp [qHat, s]
    rw [(show parabolicAffine (t0 - r ^ 2) v0 (r / 2) (8, w) = (t0 + r ^ 2, v0 + (r / 2) • w) from by
        ext
        · simp [parabolicAffine]
          ring
        rfl), physical_target_from_normalized_velocity hr]
  have hnorm : parabolicLpNormOn d FHat KHat =
      s ^ (d / ((d : Real) + 1)) * parabolicLpNormOn d F K := by
    rw [parabolicLpNormOn_pullback (t0 - r ^ 2) v0 hs F KHat]
    rw [show parabolicAffine (t0 - r ^ 2) v0 s '' KHat = K by
      exact Set.image_preimage_eq _ (parabolicAffineHomeomorph (t0 - r ^ 2) v0 s hs).surjective]
  let p := d / ((d : Real) + 1)
  have hp : 0 ≤ p := by positivity
  have hscale : s ^ p ≤ r ^ p := Real.rpow_le_rpow hs.le (by dsimp [s]; linarith) hp
  have hnormnonneg : 0 ≤ parabolicLpNormOn d F K := ENNReal.toReal_nonneg
  have herror : C * (s ^ p * parabolicLpNormOn d F K) ≤
      C * r ^ p * parabolicLpNormOn d F K := by
    calc
      C * (s ^ p * parabolicLpNormOn d F K) =
          C * s ^ p * parabolicLpNormOn d F K := by ring
      _ ≤ C * r ^ p * parabolicLpNormOn d F K := by
        gcongr
  calc
    hBox * q (t0, v0) = hBox * qHat (4, 0) := by rw [hsource]
    _ ≤ qHat (8, w) + C * parabolicLpNormOn d FHat KHat := hnormalizedOut
    _ = q (t0 + r ^ 2, v) + C * (s ^ p * parabolicLpNormOn d F K) := by
      rw [hterminal, hnorm]
    _ ≤ q (t0 + r ^ 2, v) + C * r ^ p * parabolicLpNormOn d F K := by
      linarith

end HypoellipticAleksandrov.Parabolic
