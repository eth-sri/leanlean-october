module

public import HypoellipticAleksandrov.Measure.ParabolicDyadicSaturation

/-!
# Hot-wind scaffold for source ink spots

This module proves Lemma 2.4 of Krylov--Safonov, Section 2, by a
time contraction followed by one varying-centre/Fubini contraction for each
velocity coordinate.
-/

@[expose] public noncomputable section

namespace HypoellipticAleksandrov.Parabolic

open Function MeasureTheory Set
open scoped ENNReal Topology

section
variable {d : ℕ} {Gamma : Set (TimeVelocity d)} {xi : ℝ} {q : InkSpotsBox d}
  (hq : inkSpotsStrictDense Gamma xi q)
include hq

private theorem strictDense_center_mem_unit_velocityCube :
    q.center ∈ velocityCube (0 : PDE.Vec d) 1 := by
  have hr := hq.1
  let t := q.baseTime + q.radius ^ 2 / 2
  have htUnit : (t, q.center) ∈ inkSpotsUnitBox d := hq.2.1 (by
    rw [mem_inkSpotsSourceBox_iff]
    refine ⟨?_, ?_, ?_⟩
    · dsimp [t]
      nlinarith [sq_pos_of_pos hr]
    · bound
    · intro i
      simp
      exact hr)
  rw [inkSpotsUnitBox, mem_parabolicBox_iff] at htUnit
  exact htUnit.2.2

private theorem strictDense_center_coord_bounds (j : Fin d) :
    -1 < q.center j ∧ q.center j < 1 := by
  simpa using
    abs_lt.mp (strictDense_center_mem_unit_velocityCube hq j)

end

private def windAmbientTime (eta : ℝ) : Set ℝ :=
  Ioo 0 (1 + 4 / eta)

/-- The time section of a forward source stack. -/
private def windForwardInterval {d : ℕ} (eta : ℝ) (q : InkSpotsBox d) : Set ℝ :=
  Ioo (q.baseTime + q.radius ^ 2) (inkSpotsTerminalTime eta q)

/-- Right-end interval expansion, clipped only at the left endpoint of the
ambient interval.  This is the concrete map used for the time sections. -/
private def rightEndpointExpansion (a kappa : ℝ) (I : Set ℝ) : Set ℝ :=
  Ioo (max a (sSup I - kappa * (sSup I - sInf I))) (sSup I)

private theorem volume_sUnion_rightEndpointExpansion {a b kappa : ℝ}
    (hkappa : 1 < kappa) B
    (hB : ∀ I ∈ B, IsOpenSubinterval (Ioo a b) I)
    (hbounded : Bornology.IsBounded (⋃₀ B)) :
    volume (⋃₀ (rightEndpointExpansion a kappa '' B)) ≤
      ENNReal.ofReal kappa * volume (⋃₀ B) := by
  apply volume_sUnion_monotone_interval_enlargement_of_le kappa hkappa (Ioo a b)
    isOpen_Ioo ordConnected_Ioo B (rightEndpointExpansion a kappa) hB hbounded
  · intro I hI
    have hIabove : BddAbove I :=
      ⟨b, fun x hx => (hI.2.2.2 hx).2.le⟩
    constructor
    · refine nonempty_Ioo.mpr (max_lt ?_ ?_)
      · rcases hI.1 with ⟨x, hx⟩
        exact (hI.2.2.2 hx).1.trans_le (le_csSup hIabove hx)
      · have hproduct :=
          mul_pos (zero_lt_one.trans hkappa) (sub_pos.mpr (by
            rw [isOpen_ordConnected_eq_Ioo_csInf_csSup I hI.2.1 hI.2.2.1
              hI.1 ⟨a, fun x hx => (hI.2.2.2 hx).1.le⟩ hIabove] at hI
            exact nonempty_Ioo.mp hI.1))
        linarith
    constructor
    · exact isOpen_Ioo
    constructor
    · exact ordConnected_Ioo
    · refine Ioo_subset_Ioo (le_max_left _ _) ?_
      rcases hI.1 with ⟨x, hx⟩
      apply (csSup_le_iff hIabove ⟨x, hx⟩).2
      intro y hy
      exact (hI.2.2.2 hy).2.le
  · intro I hI _
    have hIeq := isOpen_ordConnected_eq_Ioo_csInf_csSup I hI.2.1 hI.2.2.1
      hI.1 ⟨a, fun x hx => (hI.2.2.2 hx).1.le⟩ ⟨b, fun x hx => (hI.2.2.2 hx).2.le⟩
    have hlt : sInf I < sSup I := by
      rw [hIeq] at hI
      exact nonempty_Ioo.mp hI.1
    rw [hIeq, rightEndpointExpansion, csInf_Ioo hlt, csSup_Ioo hlt,
      Real.volume_Ioo, Real.volume_Ioo]
    rw [← ENNReal.ofReal_mul (le_trans zero_le_one hkappa.le)]
    apply ENNReal.ofReal_le_ofReal
    have hleft : sSup I - kappa * (sSup I - sInf I) ≤
        max a (sSup I - kappa * (sSup I - sInf I)) := le_max_right _ _
    nlinarith
  · intro I₁ I₂ hI₁ hI₂ hsub
    have hinf : sInf I₂ ≤ sInf I₁ := by
      apply le_csInf hI₁.1
      intro x hx
      exact csInf_le ⟨a, fun x hx => (hI₂.2.2.2 hx).1.le⟩ (hsub hx)
    have hsup : sSup I₁ ≤ sSup I₂ := by
      apply (csSup_le_iff ⟨b, fun x hx => (hI₁.2.2.2 hx).2.le⟩ hI₁.1).2
      intro x hx
      exact le_csSup ⟨b, fun x hx => (hI₂.2.2.2 hx).2.le⟩ (hsub hx)
    apply Ioo_subset_Ioo
    · apply max_le_max_left
      nlinarith
    · exact hsup

section
variable {d : ℕ}

private def timeSection (S : Set (TimeVelocity d)) (v : PDE.Vec d) : Set ℝ :=
  {t | (t, v) ∈ S}

private theorem volume_eq_lintegral_timeSection (S : Set (TimeVelocity d))
    (hS : MeasurableSet S) :
    volume S = ∫⁻ v, volume (timeSection S v) := by
  rw [Measure.volume_eq_prod, Measure.prod_apply_symm hS]
  rfl

/-- The source terminal contraction restricted to its time coordinate. -/
private def inkSpotsTimeContraction (eta zeta : ℝ) (q : InkSpotsBox d) :
    ℝ → ℝ :=
  fun t => inkSpotsTerminalTime eta q - zeta ^ 2 *
    (inkSpotsTerminalTime eta q - t)

/-- The first, time-only stage of the terminal contraction. -/
private def inkSpotsQ2TimeContracted (eta zeta : ℝ) (q : InkSpotsBox d) :
    Set (TimeVelocity d) :=
  (inkSpotsTimeContraction eta zeta q '' windForwardInterval eta q) ×ˢ
    (velocityCube q.center (3 * q.radius) ∩ velocityCube 0 1)

private theorem inkSpotsTimeContraction_forwardInterval {eta zeta}
    {q : InkSpotsBox d} (hzeta : 0 < zeta) :
    inkSpotsTimeContraction eta zeta q '' windForwardInterval eta q =
      Ioo (inkSpotsTerminalTime eta q - zeta ^ 2 *
        (inkSpotsTerminalTime eta q - (q.baseTime + q.radius ^ 2)))
        (inkSpotsTerminalTime eta q) := by
  unfold inkSpotsTimeContraction windForwardInterval
  let T := inkSpotsTerminalTime eta q
  have hsq := sq_pos_of_pos hzeta
  convert image_affine_Ioo hsq ((1 - zeta ^ 2) * T)
    (q.baseTime + q.radius ^ 2) T using 1 <;> ext <;> dsimp [T] <;> ring_nf

private def inkSpotsD2TimeContractedUnion (Gamma : Set (TimeVelocity d))
    (xi eta zeta : ℝ) : Set (TimeVelocity d) :=
  ⋃ q ∈ inkSpotsDenseBoxes Gamma xi, inkSpotsQ2TimeContracted eta zeta q

private theorem inkSpotsQ2TimeContracted_subset_Q2 {eta zeta}
    {q : InkSpotsBox d} (hzeta0 : 0 < zeta) (hzeta1 : zeta < 1) :
    inkSpotsQ2TimeContracted eta zeta q ⊆ inkSpotsQ2 eta q := by
  intro z hz
  rcases z with ⟨t, v⟩
  rcases hz.1 with ⟨s, hs, rfl⟩
  rw [mem_inkSpotsQ2_iff]
  refine ⟨?_, ?_, hz.2.1, hz.2.2⟩
  · change q.baseTime + q.radius ^ 2 <
      inkSpotsTerminalTime eta q - zeta ^ 2 *
        (inkSpotsTerminalTime eta q - s)
    rw [windForwardInterval, mem_Ioo] at hs
    have hdecomp :
        inkSpotsTerminalTime eta q - zeta ^ 2 *
            (inkSpotsTerminalTime eta q - s) - (q.baseTime + q.radius ^ 2) =
          (1 - zeta ^ 2) *
              (inkSpotsTerminalTime eta q - (q.baseTime + q.radius ^ 2)) +
            zeta ^ 2 * (s - (q.baseTime + q.radius ^ 2)) := by
      ring
    apply sub_pos.mp
    rw [hdecomp]
    exact add_pos
      (mul_pos (sub_pos.mpr (by
        nlinarith [mul_pos hzeta0 (sub_pos.mpr hzeta1)])) (sub_pos.mpr (hs.1.trans hs.2)))
      (mul_pos (sq_pos_of_pos hzeta0) (sub_pos.mpr hs.1))
  · change inkSpotsTerminalTime eta q - zeta ^ 2 *
      (inkSpotsTerminalTime eta q - s) < inkSpotsTerminalTime eta q
    nlinarith [mul_pos (sq_pos_of_pos hzeta0) (sub_pos.mpr hs.2)]

private def hotTimeSectionFamily (Gamma : Set (TimeVelocity d))
    (xi eta zeta : ℝ) (v : PDE.Vec d) : Set (Set ℝ) :=
  {I | ∃ q, inkSpotsStrictDense Gamma xi q ∧
    v ∈ velocityCube q.center (3 * q.radius) ∧ v ∈ velocityCube 0 1 ∧
    I = inkSpotsTimeContraction eta zeta q '' windForwardInterval eta q}

section
variable {Gamma : Set (TimeVelocity d)} {xi eta zeta : ℝ} {q : InkSpotsBox d} (heta : 0 < eta)
  (hzeta0 : 0 < zeta) (hzeta1 : zeta < 1) (hq : inkSpotsStrictDense Gamma xi q)
include heta hzeta0 hzeta1 hq

private theorem hotTimeInterval_eligible :
    IsOpenSubinterval (windAmbientTime eta)
      (inkSpotsTimeContraction eta zeta q '' windForwardInterval eta q) := by
  rw [inkSpotsTimeContraction_forwardInterval hzeta0]
  constructor
  · apply nonempty_Ioo.mpr
    have hgap : 0 < inkSpotsTerminalTime eta q -
        (q.baseTime + q.radius ^ 2) := sub_pos.mpr (by
          rw [inkSpotsTerminalTime_eq]
          have hr := sq_pos_of_pos hq.1
          field_simp
          nlinarith)
    nlinarith [mul_pos (sq_pos_of_pos hzeta0) hgap]
  constructor
  · exact isOpen_Ioo
  constructor
  · exact ordConnected_Ioo
  · intro t ht
    have himage := ht
    rw [← inkSpotsTimeContraction_forwardInterval hzeta0] at himage
    rcases himage with ⟨s, hs, rfl⟩
    have htime : (inkSpotsTimeContraction eta zeta q s, q.center) ∈
        inkSpotsQ2TimeContracted eta zeta q := by
      refine ⟨⟨s, hs, rfl⟩, ?_, ?_⟩
      · intro i
        simp only [sub_self, abs_zero]
        exact mul_pos (by norm_num) hq.1
      · exact strictDense_center_mem_unit_velocityCube hq
    have hq2 := inkSpotsQ2TimeContracted_subset_Q2 hzeta0 hzeta1 htime
    rw [mem_inkSpotsQ2_iff] at hq2
    exact (show IsOpenSubinterval (windAmbientTime eta) (windForwardInterval eta q) from by
        constructor
        · apply nonempty_Ioo.mpr
          rw [inkSpotsTerminalTime_eq]
          have hsquare := sq_pos_of_pos hq.1
          field_simp
          nlinarith
        constructor
        · exact isOpen_Ioo
        constructor
        · exact ordConnected_Ioo
        · intro t ht
          have hbase := strictDense_baseTime_nonneg hq
          have htop :=
            strictDense_baseTime_add_sq_le_one hq
          rw [windForwardInterval, mem_Ioo] at ht
          rw [windAmbientTime, mem_Ioo]
          constructor
          · nlinarith [sq_pos_of_pos hq.1]
          · rw [inkSpotsTerminalTime_eq] at ht
            have hdiv : 4 * q.radius ^ 2 / eta ≤ 4 / eta := by
              rw [div_le_div_iff_of_pos_right heta]
              nlinarith
            exact ht.2.trans_le (by linarith)).2.2.2 ⟨hq2.1, hq2.2.1⟩

private theorem hotTimeExpansion_contractedInterval :
    rightEndpointExpansion 0 (zeta ^ 2)⁻¹
        (inkSpotsTimeContraction eta zeta q '' windForwardInterval eta q) =
      windForwardInterval eta q := by
  rw [inkSpotsTimeContraction_forwardInterval hzeta0]
  unfold rightEndpointExpansion windForwardInterval
  have hsource : q.baseTime + q.radius ^ 2 < inkSpotsTerminalTime eta q := by
    rw [inkSpotsTerminalTime_eq]
    have hr := sq_pos_of_pos hq.1
    field_simp [ne_of_gt heta]
    nlinarith
  have hcontracted :
      inkSpotsTerminalTime eta q - zeta ^ 2 *
          (inkSpotsTerminalTime eta q - (q.baseTime + q.radius ^ 2)) <
        inkSpotsTerminalTime eta q := by
    nlinarith [mul_pos (sq_pos_of_pos hzeta0) (sub_pos.mpr hsource)]
  rw [csInf_Ioo hcontracted, csSup_Ioo hcontracted]
  congr 1
  rw [max_eq_right]
  · field_simp
    ring
  · have hidentity : inkSpotsTerminalTime eta q - (zeta ^ 2)⁻¹ *
        (inkSpotsTerminalTime eta q -
          (inkSpotsTerminalTime eta q - zeta ^ 2 *
            (inkSpotsTerminalTime eta q - (q.baseTime + q.radius ^ 2)))) =
        q.baseTime + q.radius ^ 2 := by
      field_simp [ne_of_gt (sq_pos_of_pos hzeta0)]
      ring
    rw [hidentity]
    exact add_nonneg (strictDense_baseTime_nonneg hq) (sq_nonneg _)

end

section
variable (Gamma : Set (TimeVelocity d)) (xi eta zeta : ℝ) (heta : 0 < eta) (hzeta0 : 0 < zeta)
  (hzeta1 : zeta < 1) (v : PDE.Vec d)
include heta hzeta0 hzeta1

private theorem volume_timeSection_inkSpotsD2_le_zeta_sq_inv_mul_timeContracted :
    volume (timeSection (inkSpotsD2 Gamma xi eta) v) ≤
      ENNReal.ofReal ((zeta ^ 2)⁻¹) *
        volume (timeSection (inkSpotsD2TimeContractedUnion Gamma xi eta zeta) v) := by
  have hsq0 := sq_pos_of_pos hzeta0
  have hsq1 : zeta ^ 2 < 1 := by
    nlinarith [mul_pos hzeta0 (sub_pos.mpr hzeta1)]
  calc
    volume (timeSection (inkSpotsD2 Gamma xi eta) v) ≤
        volume (⋃₀ (rightEndpointExpansion 0 (zeta ^ 2)⁻¹ ''
          hotTimeSectionFamily Gamma xi eta zeta v)) :=
      measure_mono (by
          intro t ht
          rw [timeSection, inkSpotsD2] at ht
          rcases mem_iUnion.1 ht with ⟨q, ht⟩
          rcases mem_iUnion.1 ht with ⟨hq, ht⟩
          rw [mem_inkSpotsQ2_iff] at ht
          refine mem_sUnion.2 ⟨rightEndpointExpansion 0 (zeta ^ 2)⁻¹
              (inkSpotsTimeContraction eta zeta q '' windForwardInterval eta q), ?_,
              ?_⟩
          exact ⟨inkSpotsTimeContraction eta zeta q '' windForwardInterval eta q,
            ⟨q, hq, ht.2.2.1, ht.2.2.2, rfl⟩, rfl⟩
          rw [hotTimeExpansion_contractedInterval heta hzeta0 hzeta1 hq]
          exact ⟨ht.1, ht.2.1⟩)
    _ ≤ ENNReal.ofReal ((zeta ^ 2)⁻¹) *
        volume (⋃₀ hotTimeSectionFamily Gamma xi eta zeta v) :=
      volume_sUnion_rightEndpointExpansion ((one_lt_inv₀ hsq0).2 hsq1) _
        (fun I hI => by
          rcases hI with ⟨q, hq, _, _, rfl⟩
          exact hotTimeInterval_eligible heta hzeta0 hzeta1 hq)
        (by
          apply (Metric.isBounded_Ioo 0 (1 + 4 / eta)).subset
          refine sUnion_subset fun I hI => ?_
          rcases hI with ⟨q, hq, _, _, rfl⟩
          exact (hotTimeInterval_eligible heta hzeta0 hzeta1 hq).2.2.2)
    _ = ENNReal.ofReal ((zeta ^ 2)⁻¹) *
        volume (timeSection (inkSpotsD2TimeContractedUnion Gamma xi eta zeta) v) := by
      rw [(show timeSection (inkSpotsD2TimeContractedUnion Gamma xi eta zeta) v = ⋃₀ hotTimeSectionFamily Gamma xi eta zeta v from by
          ext t
          constructor
          · intro ht
            rw [timeSection, inkSpotsD2TimeContractedUnion] at ht
            rcases mem_iUnion.1 ht with ⟨q, ht⟩
            rcases mem_iUnion.1 ht with ⟨hq, ht⟩
            refine mem_sUnion.2 ⟨inkSpotsTimeContraction eta zeta q ''
              windForwardInterval eta q, ?_, ht.1⟩
            exact ⟨q, hq, ht.2.1, ht.2.2, rfl⟩
          · intro ht
            rcases mem_sUnion.1 ht with ⟨I, hI, ht⟩
            rcases hI with ⟨q, hq, hvCenter, hvUnit, rfl⟩
            exact mem_iUnion.2 ⟨q, mem_iUnion.2 ⟨hq, ⟨ht, hvCenter, hvUnit⟩⟩⟩)]

end

end

/-! The remaining contractions are deliberately staged by prefix.  Keeping
the family of boxes under the union at every stage is essential: different
boxes meeting the same section have different velocity centres. -/

section
variable {d : ℕ}

private def inkSpotsVelocityPrefixContraction
    (q : InkSpotsBox d) (zeta : Real) (k : Nat) (v : PDE.Vec d) : PDE.Vec d :=
  fun j => if j.1 < k then q.center j + zeta * (v j - q.center j) else v j

private def inkSpotsQ2PrefixContracted
    (eta zeta : Real) (k : Nat) (q : InkSpotsBox d) : Set (TimeVelocity d) :=
  {z | ∃ y ∈ inkSpotsQ2 eta q,
    z.1 = inkSpotsTimeContraction eta zeta q y.1 ∧
      z.2 = inkSpotsVelocityPrefixContraction q zeta k y.2}

private def inkSpotsD2PrefixContractedUnion
    (Gamma : Set (TimeVelocity d)) (xi eta zeta : Real) (k : Nat) :
    Set (TimeVelocity d) :=
  ⋃ q ∈ inkSpotsDenseBoxes Gamma xi, inkSpotsQ2PrefixContracted eta zeta k q

private theorem inkSpotsQ2PrefixContracted_zero_eq_timeContracted
    eta zeta (q : InkSpotsBox d) :
    inkSpotsQ2PrefixContracted eta zeta 0 q = inkSpotsQ2TimeContracted eta zeta q := by
  ext z
  constructor
  · rintro ⟨y, hy, ht, hv⟩
    rcases y with ⟨t, v⟩
    rw [mem_inkSpotsQ2_iff] at hy
    have hzv := by
      funext j
      exact congrFun hv j
    refine ⟨⟨t, ⟨hy.1, hy.2.1⟩, ht.symm⟩, ?_, ?_⟩
    · rw [hzv]
      exact hy.2.2.1
    · rw [hzv]
      exact hy.2.2.2
  · rintro ⟨htime, hcenter, hunit⟩
    rcases htime with ⟨t, ht, htime⟩
    refine ⟨(t, z.2), ?_, htime.symm, ?_⟩
    · rw [mem_inkSpotsQ2_iff]
      exact ⟨ht.1, ht.2, hcenter, hunit⟩
    rfl

private theorem inkSpotsQ2PrefixContracted_eq_Q3
    eta zeta (q : InkSpotsBox d) :
    inkSpotsQ2PrefixContracted eta zeta d q = inkSpotsQ3 eta zeta q := by
  ext z
  constructor
  · rintro ⟨y, hy, ht, hv⟩
    rw [mem_inkSpotsQ3_iff]
    refine ⟨y, hy, ?_⟩
    apply Prod.ext
    · exact ht.symm
    · funext j
      rw [hv]
      dsimp [inkSpotsContraction]
      rw [inkSpotsVelocityPrefixContraction, if_pos j.isLt]
  · rw [mem_inkSpotsQ3_iff]
    rintro ⟨y, hy, hcontraction⟩
    refine ⟨y, hy, ?_, ?_⟩
    · exact congrArg Prod.fst hcontraction.symm
    · funext j
      rw [congrArg Prod.snd hcontraction.symm]
      dsimp [inkSpotsContraction]
      rw [inkSpotsVelocityPrefixContraction, if_pos j.isLt]

private theorem inkSpotsD2PrefixContractedUnion_eq_D3
    (Gamma : Set (TimeVelocity d)) xi eta zeta :
    inkSpotsD2PrefixContractedUnion Gamma xi eta zeta d = inkSpotsD3 Gamma xi eta zeta := by
  simp [inkSpotsD2PrefixContractedUnion, inkSpotsD3, inkSpotsQ2PrefixContracted_eq_Q3]

end

private def inkSpotsAffineHomeomorph (c zeta : Real) (hzeta : zeta ≠ 0) :
    Real ≃ₜ Real :=
  (Homeomorph.addLeft (-c)).trans
    ((Homeomorph.smulOfNeZero zeta hzeta).trans (Homeomorph.addLeft c))

private theorem inkSpotsAffineHomeomorph_apply c zeta hzeta
    x :
    inkSpotsAffineHomeomorph c zeta hzeta x = c + zeta * (x - c) := by
  simp [inkSpotsAffineHomeomorph, Homeomorph.addLeft, Homeomorph.smulOfNeZero]
  ring

section
variable {d : ℕ}

private def inkSpotsPrefixHomeomorph (eta zeta : Real) (k : Nat)
    (q : InkSpotsBox d) (hzeta : zeta ≠ 0) : TimeVelocity d ≃ₜ TimeVelocity d :=
  (inkSpotsAffineHomeomorph (inkSpotsTerminalTime eta q) (zeta ^ 2)
    (pow_ne_zero _ hzeta)).prodCongr
    (Homeomorph.piCongrRight fun j =>
      if _ : j.1 < k then inkSpotsAffineHomeomorph (q.center j) zeta hzeta
      else Homeomorph.refl Real)

private theorem inkSpotsPrefixHomeomorph_apply eta zeta k
    q hzeta (y : TimeVelocity d) :
    inkSpotsPrefixHomeomorph eta zeta k q hzeta y =
      (inkSpotsTimeContraction eta zeta q y.1,
        inkSpotsVelocityPrefixContraction q zeta k y.2) := by
  apply Prod.ext
  · rw [show inkSpotsTimeContraction eta zeta q y.1 =
      inkSpotsTerminalTime eta q + zeta ^ 2 *
        (y.1 - inkSpotsTerminalTime eta q) by
      unfold inkSpotsTimeContraction
      ring]
    exact inkSpotsAffineHomeomorph_apply _ _ _ _
  · funext j
    change (Homeomorph.piCongrRight fun l =>
      if _ : l.1 < k then inkSpotsAffineHomeomorph (q.center l) zeta hzeta
      else Homeomorph.refl Real) y.2 j =
        _
    rw [Homeomorph.piCongrRight_apply]
    by_cases hj : j.1 < k
    · rw [dif_pos hj, inkSpotsAffineHomeomorph_apply]
      simp [inkSpotsVelocityPrefixContraction, if_pos hj]
    · rw [dif_neg hj]
      simp only [Homeomorph.refl_apply, inkSpotsVelocityPrefixContraction, if_neg hj]
      rfl

private theorem isOpen_inkSpotsD2PrefixContractedUnion
    (Gamma : Set (TimeVelocity d)) xi eta zeta k
    (hzeta0 : 0 < zeta) :
    IsOpen (inkSpotsD2PrefixContractedUnion Gamma xi eta zeta k) := by
  rw [inkSpotsD2PrefixContractedUnion]
  apply isOpen_iUnion
  intro q
  apply isOpen_iUnion
  intro _
  rw [(show inkSpotsQ2PrefixContracted eta zeta k q = inkSpotsPrefixHomeomorph eta zeta k q hzeta0.ne' '' inkSpotsQ2 eta q from by
      ext z
      constructor
      · rintro ⟨y, hy, ht, hv⟩
        refine ⟨y, hy, ?_⟩
        rw [inkSpotsPrefixHomeomorph_apply]
        exact Prod.ext ht.symm hv.symm
      · rintro ⟨y, hy, hzy⟩
        refine ⟨y, hy, ?_, ?_⟩
        have hcomponents := congrArg Prod.fst hzy
        rw [inkSpotsPrefixHomeomorph_apply] at hcomponents
        exact hcomponents.symm
        have hcomponents := congrArg Prod.snd hzy
        rw [inkSpotsPrefixHomeomorph_apply] at hcomponents
        exact hcomponents.symm)]
  exact (inkSpotsPrefixHomeomorph eta zeta k q hzeta0.ne').isOpenMap _
    (isOpen_inkSpotsQ2 eta q)

private def inkSpotsVelocitySectionPoint (j : Fin d) (x : Real)
    (w : Fin d → Real) : TimeVelocity d :=
  (timeVelocityCoordinateEquiv d).symm
    ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) => Real)
      (Fin.succ j)).symm (x, w))

private theorem mem_timeVelocityCoordinateSection_succ_iff j
    S w x :
    x ∈ timeVelocityCoordinateSection d (Fin.succ j) S w ↔
      inkSpotsVelocitySectionPoint j x w ∈ S := by
  let e := timeVelocityCoordinateEquiv d
  let ei := MeasurableEquiv.piFinSuccAbove (fun _ => Real)
    (Fin.succ j)
  change ei.symm (x, w) ∈ e '' S ↔ _
  constructor
  · rintro ⟨z, hz, heq⟩
    have hz_eq : z = e.symm (ei.symm (x, w)) := by
      apply e.injective
      simpa using heq
    change e.symm (ei.symm (x, w)) ∈ S
    rw [← hz_eq]
    exact hz
  · intro hz
    refine ⟨e.symm (ei.symm (x, w)), hz, ?_⟩
    simp

private theorem timeVelocityCoordinateEquiv_sectionPoint j
    x w :
    timeVelocityCoordinateEquiv d (inkSpotsVelocitySectionPoint j x w) =
      (MeasurableEquiv.piFinSuccAbove (fun _ => Real)
        (Fin.succ j)).symm (x, w) := by
  simp [inkSpotsVelocitySectionPoint]

private theorem sectionPoint_velocity_eq (j : Fin d) x
    w : (inkSpotsVelocitySectionPoint j x w).2 j = x := by
  simp [inkSpotsVelocitySectionPoint, timeVelocityCoordinateEquiv, Fin.tail]

private theorem sectionPoint_velocity_eq_of_ne (j l : Fin d) x y w (h : l ≠ j) :
    (inkSpotsVelocitySectionPoint j x w).2 l = (inkSpotsVelocitySectionPoint j y w).2 l := by
  change timeVelocityCoordinateEquiv d (inkSpotsVelocitySectionPoint j x w) l.succ =
    timeVelocityCoordinateEquiv d (inkSpotsVelocitySectionPoint j y w) l.succ
  rw [timeVelocityCoordinateEquiv_sectionPoint, timeVelocityCoordinateEquiv_sectionPoint]
  simp
  obtain ⟨u, hu⟩ := Fin.exists_succAbove_eq (show l.succ ≠ j.succ by simpa using h)
  rw [← hu, Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove]

private def inkSpotsPrefixCoordinateSectionFamily
    (Gamma : Set (TimeVelocity d)) (xi eta zeta : Real) (k : Nat) (j : Fin d)
    (w : Fin d → Real) : Set (Set Real) :=
  {I | ∃ q ∈ inkSpotsDenseBoxes Gamma xi,
    I = timeVelocityCoordinateSection d (Fin.succ j)
      (inkSpotsQ2PrefixContracted eta zeta k q) w ∧ I.Nonempty}

private theorem timeVelocityCoordinateSection_prefixUnion_eq_sUnion_family
    Gamma xi eta zeta k j
    w :
    timeVelocityCoordinateSection d (Fin.succ j)
        (inkSpotsD2PrefixContractedUnion Gamma xi eta zeta k) w =
      ⋃₀ inkSpotsPrefixCoordinateSectionFamily Gamma xi eta zeta k j w := by
  ext x
  rw [mem_timeVelocityCoordinateSection_succ_iff]
  constructor
  · intro hx
    rw [inkSpotsD2PrefixContractedUnion] at hx
    rcases mem_iUnion.1 hx with ⟨q, hx⟩
    rcases mem_iUnion.1 hx with ⟨hq, hx⟩
    refine mem_sUnion.2 ⟨timeVelocityCoordinateSection d (Fin.succ j)
      (inkSpotsQ2PrefixContracted eta zeta k q) w, ?_, ?_⟩
    · refine ⟨q, hq, rfl, ⟨x, ?_⟩⟩
      rw [mem_timeVelocityCoordinateSection_succ_iff]
      exact hx
    · rw [mem_timeVelocityCoordinateSection_succ_iff]
      exact hx
  · rintro hx
    rcases mem_sUnion.1 hx with ⟨I, hI, hxI⟩
    rcases hI with ⟨q, hq, rfl, _⟩
    rw [mem_timeVelocityCoordinateSection_succ_iff] at hxI
    exact mem_iUnion.2 ⟨q, mem_iUnion.2 ⟨hq, hxI⟩⟩

private def inkSpotsHotCoordinateInterval (q : InkSpotsBox d)
    (j : Fin d) : Set Real :=
  Ioo (q.center j - 3 * q.radius) (q.center j + 3 * q.radius) ∩ Ioo (-1) 1

section
variable (eta zeta : Real) (q : InkSpotsBox d) (j : Fin d) (w : Fin d → Real)

private theorem section_prefix_eq_hotInterval_of_nonempty
  (hnonempty : (timeVelocityCoordinateSection d (Fin.succ j)
      (inkSpotsQ2PrefixContracted eta zeta j.1 q) w).Nonempty) :
    timeVelocityCoordinateSection d (Fin.succ j)
        (inkSpotsQ2PrefixContracted eta zeta j.1 q) w =
      inkSpotsHotCoordinateInterval q j := by
  obtain ⟨x₀, hx₀⟩ := hnonempty
  rw [mem_timeVelocityCoordinateSection_succ_iff] at hx₀
  rcases hx₀ with ⟨y₀, hy₀, ht₀, hv₀⟩
  have hy₀' := hy₀
  rw [mem_inkSpotsQ2_iff] at hy₀'
  ext x
  constructor
  · rw [mem_timeVelocityCoordinateSection_succ_iff]
    rintro ⟨y, hy, _, hv⟩
    rw [mem_inkSpotsQ2_iff] at hy
    have hcoord := congrFun hv j
    simp only [sectionPoint_velocity_eq, inkSpotsVelocityPrefixContraction,
      lt_self_iff_false, if_false] at hcoord
    rw [inkSpotsHotCoordinateInterval, hcoord]
    have hc := abs_lt.mp (mem_velocityCube_iff.mp hy.2.2.1 j)
    have hu : -1 < y.2 j ∧ y.2 j < 1 := by
      simpa only [Pi.zero_apply, sub_zero] using
        abs_lt.mp (mem_velocityCube_iff.mp hy.2.2.2 j)
    exact ⟨⟨by linarith [hc.1], by linarith [hc.2]⟩, hu⟩
  · intro hx
    rw [inkSpotsHotCoordinateInterval] at hx
    rw [mem_timeVelocityCoordinateSection_succ_iff]
    let v := fun l => if l = j then x else y₀.2 l
    have hvunit : v ∈ velocityCube 0 1 := by
      rw [mem_velocityCube_iff]
      intro l
      by_cases hlj : l = j
      · subst l
        simpa only [v, if_pos, Pi.zero_apply, sub_zero] using abs_lt.mpr hx.2
      · simpa only [v, if_neg hlj] using mem_velocityCube_iff.mp hy₀'.2.2.2 l
    refine ⟨(y₀.1, v), ?_, ?_, ?_⟩
    · rw [mem_inkSpotsQ2_iff]
      refine ⟨hy₀'.1, hy₀'.2.1, ?_, hvunit⟩
      rw [mem_velocityCube_iff]
      intro l
      by_cases hlj : l = j
      · subst l
        simp only [v, if_pos]
        exact abs_lt.mpr ⟨by linarith [hx.1.1], by linarith [hx.1.2]⟩
      · simpa only [v, if_neg hlj] using mem_velocityCube_iff.mp hy₀'.2.2.1 l
    · calc
        (inkSpotsVelocitySectionPoint j x w).1 =
            (inkSpotsVelocitySectionPoint j x₀ w).1 := rfl
        _ = inkSpotsTimeContraction eta zeta q y₀.1 := ht₀
    · funext l
      by_cases hlj : l = j
      · subst l
        simp only [sectionPoint_velocity_eq, inkSpotsVelocityPrefixContraction,
          lt_self_iff_false, if_false, v, if_pos]
      · calc
          (inkSpotsVelocitySectionPoint j x w).2 l =
              (inkSpotsVelocitySectionPoint j x₀ w).2 l :=
                sectionPoint_velocity_eq_of_ne _ _ _ _ _ hlj
          _ = inkSpotsVelocityPrefixContraction q zeta j.1 y₀.2 l := congrFun hv₀ l
          _ = inkSpotsVelocityPrefixContraction q zeta j.1 v l := by
            simp only [inkSpotsVelocityPrefixContraction, v, if_neg hlj]

private theorem section_prefix_succ_eq_contraction_image_of_nonempty
  (hnonempty : (timeVelocityCoordinateSection d (Fin.succ j)
      (inkSpotsQ2PrefixContracted eta zeta j.1 q) w).Nonempty) :
    timeVelocityCoordinateSection d (Fin.succ j)
        (inkSpotsQ2PrefixContracted eta zeta (j.1 + 1) q) w =
      centeredCoordinateContraction (q.center j) zeta ''
        inkSpotsHotCoordinateInterval q j := by
  obtain ⟨x₀, hx₀⟩ := hnonempty
  rw [mem_timeVelocityCoordinateSection_succ_iff] at hx₀
  rcases hx₀ with ⟨y₀, hy₀, ht₀, hv₀⟩
  have hy₀' := hy₀
  rw [mem_inkSpotsQ2_iff] at hy₀'
  ext x
  constructor
  · rw [mem_timeVelocityCoordinateSection_succ_iff]
    rintro ⟨y, hy, _, hv⟩
    rw [mem_inkSpotsQ2_iff] at hy
    refine ⟨y.2 j, ?_, ?_⟩
    · rw [inkSpotsHotCoordinateInterval]
      have hc := abs_lt.mp (mem_velocityCube_iff.mp hy.2.2.1 j)
      have hu : -1 < y.2 j ∧ y.2 j < 1 := by
        simpa only [Pi.zero_apply, sub_zero] using
          abs_lt.mp (mem_velocityCube_iff.mp hy.2.2.2 j)
      exact ⟨⟨by linarith [hc.1], by linarith [hc.2]⟩, hu⟩
    · have hcoord := congrFun hv j
      simp only [sectionPoint_velocity_eq, inkSpotsVelocityPrefixContraction,
        Nat.lt_succ_self, if_true] at hcoord
      exact hcoord.symm
  · rintro ⟨u, hu, rfl⟩
    rw [inkSpotsHotCoordinateInterval] at hu
    rw [mem_timeVelocityCoordinateSection_succ_iff]
    let v := fun l => if l = j then u else y₀.2 l
    have hvunit : v ∈ velocityCube 0 1 := by
      rw [mem_velocityCube_iff]
      intro l
      by_cases hlj : l = j
      · subst l
        simpa only [v, if_pos, Pi.zero_apply, sub_zero] using abs_lt.mpr hu.2
      · simpa only [v, if_neg hlj] using mem_velocityCube_iff.mp hy₀'.2.2.2 l
    refine ⟨(y₀.1, v), ?_, ?_, ?_⟩
    · rw [mem_inkSpotsQ2_iff]
      refine ⟨hy₀'.1, hy₀'.2.1, ?_, hvunit⟩
      rw [mem_velocityCube_iff]
      intro l
      by_cases hlj : l = j
      · subst l
        simp only [v, if_pos]
        exact abs_lt.mpr ⟨by linarith [hu.1.1], by linarith [hu.1.2]⟩
      · simpa only [v, if_neg hlj] using mem_velocityCube_iff.mp hy₀'.2.2.1 l
    · calc
        (inkSpotsVelocitySectionPoint j
            (centeredCoordinateContraction (q.center j) zeta u) w).1 =
            (inkSpotsVelocitySectionPoint j x₀ w).1 := rfl
        _ = inkSpotsTimeContraction eta zeta q y₀.1 := ht₀
    · funext l
      by_cases hlj : l = j
      · subst l
        simp only [sectionPoint_velocity_eq, inkSpotsVelocityPrefixContraction,
          Nat.lt_succ_self, v, if_pos, centeredCoordinateContraction]
      · calc
          (inkSpotsVelocitySectionPoint j
              (centeredCoordinateContraction (q.center j) zeta u) w).2 l =
              (inkSpotsVelocitySectionPoint j x₀ w).2 l :=
                sectionPoint_velocity_eq_of_ne _ _ _ _ _ hlj
          _ = inkSpotsVelocityPrefixContraction q zeta j.1 y₀.2 l := congrFun hv₀ l
          _ = inkSpotsVelocityPrefixContraction q zeta (j.1 + 1) v l := by
            by_cases hl : l.1 < j.1
            · simp only [inkSpotsVelocityPrefixContraction, if_pos hl, if_pos
                (hl.trans (Nat.lt_succ_self _)),
                v, if_neg hlj]
            · have hls : ¬ l.1 < j.1 + 1 := by omega
              simp only [inkSpotsVelocityPrefixContraction, if_neg hl, if_neg hls,
                v, if_neg hlj]

end

private def hotVelocitySectionFamily
    (Gamma : Set (TimeVelocity d)) (xi eta zeta : Real) (j : Fin d)
    (w : Fin d → Real) : Set (Set Real) :=
  {I | ∃ q ∈ inkSpotsDenseBoxes Gamma xi,
    (timeVelocityCoordinateSection d (Fin.succ j)
      (inkSpotsQ2PrefixContracted eta zeta j.1 q) w).Nonempty ∧
    I = centeredCoordinateContraction (q.center j) zeta ''
      inkSpotsHotCoordinateInterval q j}

section
variable (Gamma : Set (TimeVelocity d)) (xi eta zeta : Real)

private theorem section_prefix_succ_union_eq_sUnion_hotVelocityFamily j
    w :
    timeVelocityCoordinateSection d (Fin.succ j)
        (inkSpotsD2PrefixContractedUnion Gamma xi eta zeta (j.1 + 1)) w =
      ⋃₀ hotVelocitySectionFamily Gamma xi eta zeta j w := by
  rw [timeVelocityCoordinateSection_prefixUnion_eq_sUnion_family]
  ext x
  constructor
  · rintro hx
    rcases mem_sUnion.1 hx with ⟨I, ⟨q, hq, rfl, hne⟩, hxI⟩
    have hpre :
      (timeVelocityCoordinateSection d (Fin.succ j)
      (inkSpotsQ2PrefixContracted eta zeta j.1 q) w).Nonempty := by
      obtain ⟨x, hx⟩ := hne
      rw [mem_timeVelocityCoordinateSection_succ_iff] at hx
      rcases hx with ⟨y, hy, ht, hv⟩
      refine ⟨y.2 j, ?_⟩
      rw [mem_timeVelocityCoordinateSection_succ_iff]
      refine ⟨y, hy, ?_, ?_⟩
      · exact (rfl).trans ht
      · funext l
        by_cases hlj : l = j
        · subst l
          simp [sectionPoint_velocity_eq, inkSpotsVelocityPrefixContraction, lt_self_iff_false, if_false]
        · calc
            (inkSpotsVelocitySectionPoint j (y.2 j) w).2 l =
                (inkSpotsVelocitySectionPoint j x w).2 l :=
                  sectionPoint_velocity_eq_of_ne _ _ _ _ _ hlj
            _ = inkSpotsVelocityPrefixContraction q zeta (j.1 + 1) y.2 l := congrFun hv l
            _ = inkSpotsVelocityPrefixContraction q zeta j.1 y.2 l := by
              by_cases hl : l.1 < j.1
              · simp only [inkSpotsVelocityPrefixContraction, if_pos hl, if_pos
                  (hl.trans (Nat.lt_succ_self _))]
              · have hls : ¬ l.1 < j.1 + 1 := by omega
                simp only [inkSpotsVelocityPrefixContraction, if_neg hl, if_neg hls]
    rw [section_prefix_succ_eq_contraction_image_of_nonempty eta zeta q j w hpre] at hxI
    exact mem_sUnion.2 ⟨_, ⟨q, hq, hpre, rfl⟩, hxI⟩
  · rintro hx
    rcases mem_sUnion.1 hx with ⟨I, ⟨q, hq, hpre, rfl⟩, hxI⟩
    rw [← section_prefix_succ_eq_contraction_image_of_nonempty eta zeta q j w hpre]
      at hxI
    exact mem_sUnion.2 ⟨_, ⟨q, hq, rfl, ⟨x, hxI⟩⟩, hxI⟩

section
variable (j : Fin d) (w : Fin d → Real) (hzeta0 : 0 < zeta) (hzeta1 : zeta < 1)
include hzeta0 hzeta1

private theorem section_prefix_union_eq_sUnion_expanded_hotVelocityFamily :
    timeVelocityCoordinateSection d (Fin.succ j)
        (inkSpotsD2PrefixContractedUnion Gamma xi eta zeta j.1) w =
      ⋃₀ (boundaryShiftedMidpointExpansion zeta⁻¹ ''
        hotVelocitySectionFamily Gamma xi eta zeta j w) := by
  rw [timeVelocityCoordinateSection_prefixUnion_eq_sUnion_family]
  ext x
  constructor
  · rintro hx
    rcases mem_sUnion.1 hx with ⟨I, ⟨q, hq, rfl, hpre⟩, hxI⟩
    rw [section_prefix_eq_hotInterval_of_nonempty eta zeta q j w hpre] at hxI
    let K := centeredCoordinateContraction (q.center j) zeta ''
      inkSpotsHotCoordinateInterval q j
    have hrecover : boundaryShiftedMidpointExpansion zeta⁻¹ K =
        inkSpotsHotCoordinateInterval q j :=
          boundaryShiftedMidpointExpansion_image_centeredInterval_inter
            (q.center j) (3 * q.radius) zeta hzeta0 hzeta1
              (strictDense_center_coord_bounds hq j) (mul_pos (by norm_num) hq.1)
    exact mem_sUnion.2 ⟨boundaryShiftedMidpointExpansion zeta⁻¹ K,
      ⟨K, ⟨q, hq, hpre, rfl⟩, rfl⟩, by rw [hrecover]; exact hxI⟩
  · rintro hx
    rcases mem_sUnion.1 hx with ⟨E, ⟨K, ⟨q, hq, hpre, rfl⟩, rfl⟩, hxE⟩
    change x ∈ boundaryShiftedMidpointExpansion zeta⁻¹
      ((fun u => q.center j + zeta * (u - q.center j)) ''
        (Ioo (q.center j - 3 * q.radius) (q.center j + 3 * q.radius) ∩ Ioo (-1) 1))
      at hxE
    rw [boundaryShiftedMidpointExpansion_image_centeredInterval_inter
      (q.center j) (3 * q.radius) zeta hzeta0 hzeta1
        (strictDense_center_coord_bounds hq j) (mul_pos (by norm_num) hq.1)] at hxE
    have hxJ : x ∈ inkSpotsHotCoordinateInterval q j := hxE
    rw [← section_prefix_eq_hotInterval_of_nonempty eta zeta q j w hpre] at hxJ
    exact mem_sUnion.2 ⟨_, ⟨q, hq, rfl, hpre⟩, hxJ⟩

private theorem hotVelocitySectionFamily_eligible :
    ∀ I ∈ hotVelocitySectionFamily Gamma xi eta zeta j w,
      IsOpenSubinterval (Ioo (-1) 1) I := by
  rintro I ⟨q, hq, _, rfl⟩
  have hr := hq.1
  exact (isClippedCoordinateInterval_centeredCoordinateContraction_image
    (q.center j) zeta hzeta0 hzeta1
      ⟨show IsOpenSubinterval (Ioo (-1) 1) (inkSpotsHotCoordinateInterval q j) from by
          refine ⟨⟨q.center j, ⟨?_, strictDense_center_coord_bounds hq j⟩⟩, isOpen_Ioo.inter isOpen_Ioo,
            ordConnected_Ioo.inter ordConnected_Ioo, inter_subset_right⟩
          constructor <;> nlinarith,
        ⟨⟨by nlinarith, by nlinarith⟩, strictDense_center_coord_bounds hq j⟩⟩).1

end

private theorem volume_prefix_spatial_contraction (hzeta0 : 0 < zeta) (hzeta1 : zeta < 1) k (hk : k ≤ d) :
    volume (inkSpotsD2PrefixContractedUnion Gamma xi eta zeta 0) ≤
      (ENNReal.ofReal zeta⁻¹) ^ k *
        volume (inkSpotsD2PrefixContractedUnion Gamma xi eta zeta k) := by
  induction k with
  | zero => simp
  | succ k ih =>
      calc
        volume (inkSpotsD2PrefixContractedUnion Gamma xi eta zeta 0) ≤
            ENNReal.ofReal zeta⁻¹ ^ k *
              volume (inkSpotsD2PrefixContractedUnion Gamma xi eta zeta k) :=
          ih (Nat.le_of_succ_le hk)
        _ ≤ ENNReal.ofReal zeta⁻¹ ^ k *
              (ENNReal.ofReal zeta⁻¹ *
                volume (inkSpotsD2PrefixContractedUnion Gamma xi eta zeta (k + 1))) :=
          mul_le_mul_right (by
              let j : Fin d := ⟨k, (Nat.lt_of_succ_le hk)⟩
              apply volume_timeVelocity_le_of_forall_volume_coordinateSection_le
                (Fin.succ j) _ _
                (isOpen_inkSpotsD2PrefixContractedUnion Gamma xi eta zeta k hzeta0).measurableSet
                (isOpen_inkSpotsD2PrefixContractedUnion Gamma xi eta zeta (k + 1)
                  hzeta0).measurableSet zeta⁻¹
              intro w
              have hvary := volume_sUnion_boundaryShiftedMidpointExpansion zeta⁻¹
                ((one_lt_inv₀ hzeta0).2 hzeta1)
                (hotVelocitySectionFamily Gamma xi eta zeta j w)
                (hotVelocitySectionFamily_eligible Gamma xi eta zeta j w hzeta0 hzeta1)
              rw [section_prefix_union_eq_sUnion_expanded_hotVelocityFamily
                Gamma xi eta zeta j w hzeta0 hzeta1, section_prefix_succ_union_eq_sUnion_hotVelocityFamily
                Gamma xi eta zeta j w]
              exact hvary) _
        _ = ENNReal.ofReal zeta⁻¹ ^ (k + 1) *
              volume (inkSpotsD2PrefixContractedUnion Gamma xi eta zeta (k + 1)) := by
          rw [pow_succ]
          ac_rfl

end

private theorem inkSpotsQ2PrefixContracted_subset_Q2
    {Gamma} {xi eta zeta} {q : InkSpotsBox d}
    (hq : q ∈ inkSpotsDenseBoxes Gamma xi) (hzeta0 : 0 < zeta)
    (hzeta1 : zeta < 1) k :
    inkSpotsQ2PrefixContracted eta zeta k q ⊆ inkSpotsQ2 eta q := by
  rintro z ⟨y, hy, ht, hv⟩
  have hy' := hy
  rw [mem_inkSpotsQ2_iff] at hy'
  have htime : (z.1, y.2) ∈ inkSpotsQ2 eta q :=
    inkSpotsQ2TimeContracted_subset_Q2 hzeta0 hzeta1
      ⟨⟨y.1, ⟨hy'.1, hy'.2.1⟩, ht.symm⟩, hy'.2.2.1, hy'.2.2.2⟩
  rw [mem_inkSpotsQ2_iff] at htime ⊢
  refine ⟨htime.1, htime.2.1, ?_, ?_⟩
  · rw [mem_velocityCube_iff]
    intro l
    rw [hv, inkSpotsVelocityPrefixContraction]
    by_cases hl : l.1 < k
    · rw [if_pos hl]
      have hyc := mem_velocityCube_iff.mp hy'.2.2.1 l
      rw [show q.center l + zeta * (y.2 l - q.center l) - q.center l =
        zeta * (y.2 l - q.center l) by ring, abs_mul, abs_of_pos hzeta0]
      nlinarith [abs_nonneg (y.2 l - q.center l)]
    · rw [if_neg hl]
      exact mem_velocityCube_iff.mp hy'.2.2.1 l
  · rw [mem_velocityCube_iff]
    intro l
    rw [hv, inkSpotsVelocityPrefixContraction]
    by_cases hl : l.1 < k
    · rw [if_pos hl]
      have hc := strictDense_center_coord_bounds hq l
      have hyv := by
        simpa using
          abs_lt.mp (mem_velocityCube_iff.mp hy'.2.2.2 l)
      rw [Pi.zero_apply, sub_zero, abs_lt]
      constructor <;> nlinarith
    · rw [if_neg hl]
      exact mem_velocityCube_iff.mp hy'.2.2.2 l

end

/-- Krylov--Safonov, Lemma 2.4 (hot wind): the forward source union is controlled by
its terminal contraction in time and every velocity coordinate. -/
theorem volume_inkSpotsD2_toReal_le_zeta_zpow_mul_D3
    {d} (Gamma : Set (TimeVelocity d)) xi eta zeta
    (heta : 0 < eta) (hzeta0 : 0 < zeta) (hzeta1 : zeta < 1) :
    (volume (inkSpotsD2 Gamma xi eta)).toReal ≤
      zeta ^ (-((d : ℤ) + 2)) *
        (volume (inkSpotsD3 Gamma xi eta zeta)).toReal := by
  have htime :
    volume (inkSpotsD2 Gamma xi eta) ≤
    ENNReal.ofReal ((zeta ^ 2)⁻¹) *
      volume (inkSpotsD2TimeContractedUnion Gamma xi eta zeta) := by
    rw [volume_eq_lintegral_timeSection _ (measurableSet_inkSpotsD2 Gamma xi eta),
      volume_eq_lintegral_timeSection _
        (show IsOpen (inkSpotsD2TimeContractedUnion Gamma xi eta zeta) from by
            rw [inkSpotsD2TimeContractedUnion]
            apply isOpen_iUnion
            intro q
            apply isOpen_iUnion
            intro _
            rw [inkSpotsQ2TimeContracted, inkSpotsTimeContraction_forwardInterval hzeta0]
            exact isOpen_Ioo.prod ((isOpen_velocityCube _ _).inter (isOpen_velocityCube _ _))).measurableSet]
    calc
      (∫⁻ v, volume (timeSection (inkSpotsD2 Gamma xi eta) v)) ≤
          ∫⁻ v, ENNReal.ofReal ((zeta ^ 2)⁻¹) *
            volume (timeSection (inkSpotsD2TimeContractedUnion Gamma xi eta zeta) v) :=
        lintegral_mono (volume_timeSection_inkSpotsD2_le_zeta_sq_inv_mul_timeContracted
            Gamma xi eta zeta heta hzeta0 hzeta1)
      _ = ENNReal.ofReal ((zeta ^ 2)⁻¹) *
          ∫⁻ v, volume (timeSection (inkSpotsD2TimeContractedUnion Gamma xi eta zeta) v) :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
  have hspace := volume_prefix_spatial_contraction
    Gamma xi eta zeta hzeta0 hzeta1 d le_rfl
  rw [show inkSpotsD2PrefixContractedUnion Gamma xi eta zeta 0 = inkSpotsD2TimeContractedUnion Gamma xi eta zeta from by
      simp [inkSpotsD2PrefixContractedUnion, inkSpotsD2TimeContractedUnion,
        inkSpotsQ2PrefixContracted_zero_eq_timeContracted],
    inkSpotsD2PrefixContractedUnion_eq_D3] at hspace
  have hreal := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
      (ne_top_of_le_ne_top (volume_inkSpotsD2_ne_top Gamma xi eta heta)
        (measure_mono (show inkSpotsD3 Gamma xi eta zeta ⊆ inkSpotsD2 Gamma xi eta from by
            rw [← inkSpotsD2PrefixContractedUnion_eq_D3]
            intro z hz
            rw [inkSpotsD2PrefixContractedUnion] at hz
            rcases mem_iUnion.1 hz with ⟨q, hz⟩
            rcases mem_iUnion.1 hz with ⟨hq, hz⟩
            exact mem_iUnion.2 ⟨q, mem_iUnion.2 ⟨hq,
              inkSpotsQ2PrefixContracted_subset_Q2 hq hzeta0 hzeta1 d hz⟩⟩))))) (by
    calc
      volume (inkSpotsD2 Gamma xi eta) ≤
          ENNReal.ofReal ((zeta ^ 2)⁻¹) *
            volume (inkSpotsD2TimeContractedUnion Gamma xi eta zeta) := htime
      _ ≤ ENNReal.ofReal ((zeta ^ 2)⁻¹) *
          (ENNReal.ofReal zeta⁻¹ ^ d *
            volume (inkSpotsD3 Gamma xi eta zeta)) :=
        mul_le_mul_right hspace _)
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal (by positivity : 0 ≤ (zeta ^ 2)⁻¹),
    ENNReal.toReal_ofReal (by positivity : 0 ≤ zeta⁻¹), ← mul_assoc,
    show ((zeta ^ 2)⁻¹) * (zeta⁻¹) ^ d = zeta ^ (-((d : Int) + 2)) from by
        have htime : (zeta ^ 2)⁻¹ = zeta ^ (-2 : Int) :=
          (zpow_neg zeta 2).symm
        have hspace : (zeta⁻¹) ^ d = zeta ^ (-(d : Int)) := by simp
        rw [htime, hspace, ← zpow_add₀ hzeta0.ne']
        congr 1
        omega] at hreal
  exact hreal

/-!
# Aggregate ink-spots volume estimate

This file composes the dyadic saturation, wind, and hot-wind bounds into the
Krylov--Safonov Lemma 2.5 estimate for the third ink-spots enlargement.
-/

/-- Krylov--Safonov, Lemma 2.5: the initial measurable set is controlled by its third
ink-spots enlargement. -/
theorem volume_Gamma_le_inkSpotsD3
    d Gamma xi eta zeta
    (hGamma : MeasurableSet Gamma)
    (hGammaUnit : Gamma ⊆ inkSpotsUnitBox d)
    (hxi : xi ∈ Set.Ioo 0 1)
    (heta : eta ∈ Set.Ioo 0 1)
    (hzeta : zeta ∈ Set.Ioo 0 1)
    (hsubcritical : (volume Gamma).toReal <
      xi * (volume (inkSpotsUnitBox d)).toReal) :
    (volume Gamma).toReal ≤
      xi * (1 + eta) * zeta ^ (-((d : Int) + 2)) *
        (volume (inkSpotsD3 Gamma xi eta zeta)).toReal := by
  have hD1 := (volume_Gamma_le_xi_volume_inkSpotsD1 d Gamma xi hGamma hGammaUnit hxi
    hsubcritical).2
  have hwind := volume_inkSpotsD1_toReal_le_one_add_eta_mul_D2 Gamma xi eta heta.1 heta.2
  have hhot := volume_inkSpotsD2_toReal_le_zeta_zpow_mul_D3
    Gamma xi eta zeta heta.1 hzeta.1 hzeta.2
  have hxi_nonneg := hxi.1.le
  have hone_eta_nonneg := (add_pos_of_pos_of_nonneg zero_lt_one heta.1.le).le
  calc
    (volume Gamma).toReal ≤ xi * (volume (inkSpotsD1 Gamma xi)).toReal := hD1
    _ ≤ xi * ((1 + eta) * (volume (inkSpotsD2 Gamma xi eta)).toReal) :=
      mul_le_mul_of_nonneg_left hwind hxi_nonneg
    _ ≤ xi * ((1 + eta) * (zeta ^ (-((d : Int) + 2)) *
        (volume (inkSpotsD3 Gamma xi eta zeta)).toReal)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hhot hone_eta_nonneg) hxi_nonneg
    _ = xi * (1 + eta) * zeta ^ (-((d : Int) + 2)) *
        (volume (inkSpotsD3 Gamma xi eta zeta)).toReal := by
      simp [mul_assoc]

end HypoellipticAleksandrov.Parabolic
