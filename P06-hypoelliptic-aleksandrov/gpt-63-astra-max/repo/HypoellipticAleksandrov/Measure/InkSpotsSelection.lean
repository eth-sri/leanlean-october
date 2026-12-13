module

public import HypoellipticAleksandrov.Parabolic.ScalingMeasure
public import Mathlib.MeasureTheory.Integral.Marginal
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Tactic

/-!
# Source geometry for parabolic ink spots

This module fixes the box geometry in Section 2 of Krylov--Safonov used by
the crawling-of-ink-spots argument.  It contains only the source boxes,
their three enlargements, their ambient unions, and their elementary
topological and measure properties.  It does not contain the density
saturation lemma or either wind estimate.
-/

@[expose] public noncomputable section

namespace HypoellipticAleksandrov.Parabolic

open MeasureTheory Set
open scoped ENNReal Topology

/-- Parameters of a source box \(Q_{1,R}(t_0,v_0)\).  Positivity is deliberately
kept out of the data and belongs to the strict-dense predicate. -/
structure InkSpotsBox (d : ℕ) where
  radius : ℝ
  baseTime : ℝ
  center : PDE.Vec d

/-- The source reference box \(Q_1=Q_{1,1}(0,0)\). -/
def inkSpotsUnitBox (d : ℕ) : Set (TimeVelocity d) :=
  parabolicBox 1 1 0 0

section
variable {d : ℕ}

/-- The source box \(Q=Q_{1,R}(t_0,v_0)\). -/
def inkSpotsSourceBox (q : InkSpotsBox d) : Set (TimeVelocity d) :=
  parabolicBox 1 q.radius q.baseTime q.center

/-- The first source enlargement \(Q^1\), including its required clipping by
the reference box. -/
def inkSpotsQ1 (q : InkSpotsBox d) : Set (TimeVelocity d) :=
  parabolicBox (7 / 9 : ℝ) (3 * q.radius)
    (q.baseTime - 3 * q.radius ^ 2) q.center ∩ inkSpotsUnitBox d

/-- The forward source enlargement \(Q^2\).  Its time interval is not clipped
by the reference box. -/
def inkSpotsQ2 (eta : ℝ) (q : InkSpotsBox d) :
    Set (TimeVelocity d) :=
  Ioo (q.baseTime + q.radius ^ 2)
      (q.baseTime + q.radius ^ 2 + 4 * q.radius ^ 2 / eta) ×ˢ
    (velocityCube q.center (3 * q.radius) ∩ velocityCube 0 1)

/-- The terminal time at the right edge of \(Q^2\). -/
def inkSpotsTerminalTime (eta : ℝ) (q : InkSpotsBox d) : ℝ :=
  q.baseTime + q.radius ^ 2 + 4 * q.radius ^ 2 / eta

/-- The source terminal contraction \(S_\zeta\). -/
def inkSpotsContraction (eta zeta : ℝ) (q : InkSpotsBox d) :
    TimeVelocity d → TimeVelocity d :=
  fun z ↦
    (inkSpotsTerminalTime eta q - zeta ^ 2 *
        (inkSpotsTerminalTime eta q - z.1),
      q.center + zeta • (z.2 - q.center))

/-- The source set \(Q^3=S_\zeta(Q^2)\). -/
def inkSpotsQ3 (eta zeta : ℝ) (q : InkSpotsBox d) :
    Set (TimeVelocity d) :=
  inkSpotsContraction eta zeta q '' inkSpotsQ2 eta q

/-- The strict source density condition.  Radius positivity is visible here,
not hidden in the box parameter structure. -/
def inkSpotsStrictDense (Gamma : Set (TimeVelocity d)) (xi : ℝ)
    (q : InkSpotsBox d) : Prop :=
  0 < q.radius ∧
    inkSpotsSourceBox q ⊆ inkSpotsUnitBox d ∧
    xi * (volume (inkSpotsSourceBox q)).toReal <
      (volume (inkSpotsSourceBox q ∩ Gamma)).toReal

/-- The actual source family of strict dense boxes. -/
def inkSpotsDenseBoxes (Gamma : Set (TimeVelocity d)) (xi : ℝ) :
    Set (InkSpotsBox d) :=
  {q | inkSpotsStrictDense Gamma xi q}

/-- The source union \(D^1=\bigcup_{Q\in\mathcal B}Q^1\). -/
def inkSpotsD1 (Gamma : Set (TimeVelocity d)) (xi : ℝ) :
    Set (TimeVelocity d) :=
  ⋃ q ∈ inkSpotsDenseBoxes Gamma xi, inkSpotsQ1 q

/-- The source union \(D^2=\bigcup_{Q\in\mathcal B}Q^2\). -/
def inkSpotsD2 (Gamma : Set (TimeVelocity d)) (xi eta : ℝ) :
    Set (TimeVelocity d) :=
  ⋃ q ∈ inkSpotsDenseBoxes Gamma xi, inkSpotsQ2 eta q

/-- The source union \(D^3=\bigcup_{Q\in\mathcal B}Q^3\). -/
def inkSpotsD3 (Gamma : Set (TimeVelocity d)) (xi eta zeta : ℝ) :
    Set (TimeVelocity d) :=
  ⋃ q ∈ inkSpotsDenseBoxes Gamma xi, inkSpotsQ3 eta zeta q

section
variable {q : InkSpotsBox d} {t : ℝ} {v : PDE.Vec d}

@[simp] theorem mem_inkSpotsSourceBox_iff :
    (t, v) ∈ inkSpotsSourceBox q ↔
      q.baseTime < t ∧ t < q.baseTime + q.radius ^ 2 ∧
        v ∈ velocityCube q.center q.radius :=
  by
    simpa only [inkSpotsSourceBox, one_mul] using
      mem_parabolicBox_iff (vartheta := 1) (r := q.radius)
        (t₀ := q.baseTime) (t := t) (v₀ := q.center) (v := v)

@[simp] theorem mem_inkSpotsQ1_iff :
    (t, v) ∈ inkSpotsQ1 q ↔
      q.baseTime - 3 * q.radius ^ 2 < t ∧
        t < q.baseTime - 3 * q.radius ^ 2 +
          (7 / 9) * (3 * q.radius) ^ 2 ∧
        v ∈ velocityCube q.center (3 * q.radius) ∧
        (t, v) ∈ inkSpotsUnitBox d :=
  by
    rw [inkSpotsQ1, mem_inter_iff, mem_parabolicBox_iff]
    constructor
    · rintro ⟨⟨htLower, htUpper, hv⟩, hz⟩
      exact ⟨htLower, htUpper, hv, hz⟩
    · rintro ⟨htLower, htUpper, hv, hz⟩
      exact ⟨⟨htLower, htUpper, hv⟩, hz⟩

end

@[simp] theorem mem_inkSpotsQ2_iff {eta} {q}
    {t} {v : PDE.Vec d} :
    (t, v) ∈ inkSpotsQ2 eta q ↔
      q.baseTime + q.radius ^ 2 < t ∧
        t < inkSpotsTerminalTime eta q ∧
        v ∈ velocityCube q.center (3 * q.radius) ∧
        v ∈ velocityCube 0 1 :=
  by
    constructor
    · rintro ⟨⟨htLower, htUpper⟩, hvCenter, hvUnit⟩
      exact ⟨htLower, htUpper, hvCenter, hvUnit⟩
    · rintro ⟨htLower, htUpper, hvCenter, hvUnit⟩
      exact ⟨⟨htLower, htUpper⟩, hvCenter, hvUnit⟩

@[simp] theorem mem_inkSpotsQ3_iff {eta zeta}
    {q} {z : TimeVelocity d} :
    z ∈ inkSpotsQ3 eta zeta q ↔
      ∃ y ∈ inkSpotsQ2 eta q, inkSpotsContraction eta zeta q y = z :=
  Iff.rfl

@[simp] theorem inkSpotsTerminalTime_eq eta (q : InkSpotsBox d) :
    inkSpotsTerminalTime eta q =
      q.baseTime + q.radius ^ 2 + 4 * q.radius ^ 2 / eta :=
  rfl

/-- The source box is contained in its clipped first enlargement whenever it
is a genuine positive-radius subbox of the reference box. -/
theorem inkSpotsSourceBox_subset_Q1 {q}
    (hr : 0 < q.radius) (hq : inkSpotsSourceBox q ⊆ inkSpotsUnitBox d) :
    inkSpotsSourceBox q ⊆ inkSpotsQ1 q := by
  intro z hz
  refine ⟨?_, hq hz⟩
  rcases z with ⟨t, v⟩
  rw [mem_inkSpotsSourceBox_iff] at hz
  rw [mem_parabolicBox_iff]
  constructor
  · nlinarith [sq_pos_of_pos hr]
  constructor
  · norm_num
    nlinarith [sq_pos_of_pos hr]
  · intro i
    have hi := hz.2.2 i
    linarith

/-- Every strict dense source box is contained in its first source
enlargement. -/
theorem inkSpotsSourceBox_subset_Q1_of_strictDense
    {Gamma} {xi} {q : InkSpotsBox d}
    (hq : inkSpotsStrictDense Gamma xi q) :
    inkSpotsSourceBox q ⊆ inkSpotsQ1 q :=
  inkSpotsSourceBox_subset_Q1 hq.1 hq.2.1

/-- The forward source enlargement is open. -/
theorem isOpen_inkSpotsQ2 eta (q : InkSpotsBox d) :
    IsOpen (inkSpotsQ2 eta q) :=
  isOpen_Ioo.prod ((isOpen_velocityCube _ _).inter (isOpen_velocityCube _ _))

section
variable (Gamma : Set (TimeVelocity d))

/-- The source \(D^1\) is open. -/
theorem isOpen_inkSpotsD1 xi :
    IsOpen (inkSpotsD1 Gamma xi) := by
  apply isOpen_iUnion
  intro q
  apply isOpen_iUnion
  intro hq
  exact (isOpen_parabolicBox _ _ _ _).inter (isOpen_parabolicBox _ _ _ _)

/-- The source \(D^2\) is measurable. -/
theorem measurableSet_inkSpotsD2
    xi eta :
    MeasurableSet (inkSpotsD2 Gamma xi eta) :=
  (show IsOpen (inkSpotsD2 Gamma xi eta) from by
      apply isOpen_iUnion
      intro q
      apply isOpen_iUnion
      intro hq
      exact isOpen_inkSpotsQ2 eta q).measurableSet

end

end

open Function

/-!
# Wind estimate for source ink spots

This module proves the measure-theoretic wind estimate of Krylov--Safonov, Lemma 2.3 in
Section 2 of Krylov--Safonov. It applies the interval-union lemma on concrete
time sections and then integrates those section inequalities.
-/

section
variable {d : ℕ} {Gamma : Set (TimeVelocity d)} {xi : ℝ} {q : InkSpotsBox d}
  (hq : inkSpotsStrictDense Gamma xi q)
include hq

private theorem strictDense_timeInterval_subset_unit :
    Ioo q.baseTime (q.baseTime + q.radius ^ 2) ⊆ Ioo 0 1 := by
  intro t ht
  have htUnit : (t, q.center) ∈ inkSpotsUnitBox d := hq.2.1 (by
    rw [mem_inkSpotsSourceBox_iff]
    refine ⟨ht.1, ht.2, ?_⟩
    · intro i
      simp
      exact hq.1)
  rw [inkSpotsUnitBox, mem_parabolicBox_iff] at htUnit
  constructor
  · exact htUnit.1
  · convert htUnit.2.1 using 1
    norm_num

theorem strictDense_baseTime_nonneg :
    0 ≤ q.baseTime := (Ioo_subset_Ioo_iff (by
    nlinarith [sq_pos_of_pos hq.1])).mp (strictDense_timeInterval_subset_unit hq) |>.1

theorem strictDense_baseTime_add_sq_le_one :
    q.baseTime + q.radius ^ 2 ≤ 1 := (Ioo_subset_Ioo_iff (by
    nlinarith [sq_pos_of_pos hq.1])).mp (strictDense_timeInterval_subset_unit hq) |>.2

end

private def windAmbientTime (eta : ℝ) : Set ℝ :=
  Ioo 0 (1 + 4 / eta)

section
variable (d : ℕ)

private def windAmbientVelocity : Set (PDE.Vec d) :=
  velocityCube (0 : PDE.Vec d) 1

private def windAmbient (eta : ℝ) : Set (TimeVelocity d) :=
  windAmbientTime eta ×ˢ windAmbientVelocity d

end

section
variable {d : ℕ}

private theorem inkSpotsQ2_subset_windAmbient {eta}
    {Gamma} {xi} {q}
    (heta : 0 < eta) (hq : inkSpotsStrictDense Gamma xi q) :
    inkSpotsQ2 eta q ⊆ windAmbient d eta := by
  intro z hz
  rcases z with ⟨t, v⟩
  rw [mem_inkSpotsQ2_iff] at hz
  refine ⟨?_, hz.2.2.2⟩
  constructor
  · have hbase := strictDense_baseTime_nonneg hq
    nlinarith [sq_pos_of_pos hq.1]
  · have htop :=
      strictDense_baseTime_add_sq_le_one hq
    have hsquare : q.radius ^ 2 ≤ 1 := by nlinarith [strictDense_baseTime_nonneg hq]
    rw [inkSpotsTerminalTime_eq] at hz
    have hdiv : 4 * q.radius ^ 2 / eta ≤ 4 / eta := by
      rw [div_le_div_iff_of_pos_right heta]
      nlinarith
    exact hz.2.1.trans_le (by linarith)

/-- The time section of a forward source stack. -/
private def windForwardInterval (eta : ℝ) (q : InkSpotsBox d) : Set ℝ :=
  Ioo (q.baseTime + q.radius ^ 2) (inkSpotsTerminalTime eta q)

/-- The uncut right-end expansion of a forward stack.  The first source
enlargement is later clipped by the reference unit box. -/
private def windExpandedInterval (eta : ℝ) (q : InkSpotsBox d) : Set ℝ :=
  Ioo (q.baseTime - 3 * q.radius ^ 2) (inkSpotsTerminalTime eta q)

end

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

private def windSectionFamily (Gamma : Set (TimeVelocity d))
    (xi eta : ℝ) (v : PDE.Vec d) : Set (Set ℝ) :=
  {I | ∃ q, inkSpotsStrictDense Gamma xi q ∧
    v ∈ velocityCube q.center (3 * q.radius) ∧ v ∈ velocityCube 0 1 ∧
    I = windForwardInterval eta q}

private theorem windForwardInterval_eligible
    {Gamma} {xi eta} {q : InkSpotsBox d}
    (heta : 0 < eta) (hq : inkSpotsStrictDense Gamma xi q) :
    IsOpenSubinterval (windAmbientTime eta) (windForwardInterval eta q) := by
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
      exact ht.2.trans_le (by linarith)

private theorem timeSection_inkSpotsD1_subset_expanded_windSections
    {Gamma} {xi eta} (heta : 0 < eta)
    (heta1 : eta < 1) (v : PDE.Vec d) :
    timeSection (inkSpotsD1 Gamma xi) v ⊆
      ⋃₀ (rightEndpointExpansion 0 (1 + eta) ''
        windSectionFamily Gamma xi eta v) := by
  intro t ht
  rw [timeSection, inkSpotsD1] at ht
  rcases mem_iUnion.1 ht with ⟨q, ht⟩
  rcases mem_iUnion.1 ht with ⟨hq, ht⟩
  have htQ1 := ht
  rw [mem_inkSpotsQ1_iff] at ht
  have hExpanded : t ∈ windExpandedInterval eta q := by
    rw [mem_inkSpotsQ1_iff] at htQ1
    rw [windExpandedInterval, mem_Ioo]
    constructor
    · exact htQ1.1
    · rw [inkSpotsTerminalTime_eq]
      norm_num at htQ1
      have hdiv : 4 * q.radius ^ 2 ≤ 4 * q.radius ^ 2 / eta := by
        rw [le_div_iff₀ heta]
        nlinarith [sq_pos_of_pos hq.1]
      linarith
  refine mem_sUnion.2 ⟨rightEndpointExpansion 0 (1 + eta)
      (windForwardInterval eta q), ?_, by
        rw [show rightEndpointExpansion 0 (1 + eta) (windForwardInterval eta q) = Ioo (max 0 (q.baseTime - 3 * q.radius ^ 2)) (inkSpotsTerminalTime eta q) from by
            unfold rightEndpointExpansion windForwardInterval
            have hnonempty : q.baseTime + q.radius ^ 2 < inkSpotsTerminalTime eta q := by
              rw [inkSpotsTerminalTime_eq]
              field_simp
              nlinarith
            rw [csInf_Ioo hnonempty, csSup_Ioo hnonempty]
            congr 2
            rw [inkSpotsTerminalTime_eq]
            field_simp
            ring]
        rw [windExpandedInterval, mem_Ioo] at hExpanded
        constructor
        · exact max_lt (by
            rw [inkSpotsUnitBox, mem_parabolicBox_iff] at ht
            exact ht.2.2.2.1) hExpanded.1
        · exact hExpanded.2⟩
  refine ⟨windForwardInterval eta q,
    ⟨q, hq, ht.2.2.1, ?_, rfl⟩, rfl⟩
  have hUnit := ht.2.2.2
  rw [inkSpotsUnitBox, mem_parabolicBox_iff] at hUnit
  exact hUnit.2.2

private theorem volume_timeSection_inkSpotsD1_le_one_add_eta_mul_D2
    Gamma xi eta (heta : 0 < eta)
    (heta1 : eta < 1) (v : PDE.Vec d) :
    volume (timeSection (inkSpotsD1 Gamma xi) v) ≤
      ENNReal.ofReal (1 + eta) *
        volume (timeSection (inkSpotsD2 Gamma xi eta) v) := by
  calc
    volume (timeSection (inkSpotsD1 Gamma xi) v) ≤
        volume (⋃₀ (rightEndpointExpansion 0 (1 + eta) ''
          windSectionFamily Gamma xi eta v)) :=
      measure_mono (timeSection_inkSpotsD1_subset_expanded_windSections heta heta1 v)
    _ ≤ ENNReal.ofReal (1 + eta) *
        volume (⋃₀ windSectionFamily Gamma xi eta v) :=
      volume_sUnion_rightEndpointExpansion (by linarith) _
        (fun I hI => by
          rcases hI with ⟨q, hq, _, _, rfl⟩
          exact windForwardInterval_eligible heta hq)
        (by
          apply (Metric.isBounded_Ioo 0 (1 + 4 / eta)).subset
          refine sUnion_subset fun I hI => ?_
          rcases hI with ⟨q, hq, _, _, rfl⟩
          exact (windForwardInterval_eligible heta hq).2.2.2)
    _ = ENNReal.ofReal (1 + eta) *
        volume (timeSection (inkSpotsD2 Gamma xi eta) v) := by
      rw [(show timeSection (inkSpotsD2 Gamma xi eta) v = ⋃₀ windSectionFamily Gamma xi eta v from by
          ext t
          constructor
          · intro ht
            rw [timeSection, inkSpotsD2] at ht
            rcases mem_iUnion.1 ht with ⟨q, ht⟩
            rcases mem_iUnion.1 ht with ⟨hq, ht⟩
            rw [mem_inkSpotsQ2_iff] at ht
            refine mem_sUnion.2 ⟨windForwardInterval eta q, ?_, ⟨ht.1, ht.2.1⟩⟩
            exact ⟨q, hq, ht.2.2.1, ht.2.2.2, rfl⟩
          · intro ht
            rcases mem_sUnion.1 ht with ⟨I, hI, ht⟩
            rcases hI with ⟨q, hq, hvCenter, hvUnit, rfl⟩
            exact mem_iUnion.2 ⟨q, mem_iUnion.2 ⟨hq,
              mem_inkSpotsQ2_iff.2 ⟨ht.1, ht.2, hvCenter, hvUnit⟩⟩⟩)]

private theorem volume_eq_lintegral_timeSection (S : Set (TimeVelocity d))
    (hS : MeasurableSet S) :
    volume S = ∫⁻ v, volume (timeSection S v) := by
  rw [Measure.volume_eq_prod, Measure.prod_apply_symm hS]
  rfl

section
variable (Gamma : Set (TimeVelocity d)) (xi eta : ℝ) (heta : 0 < eta)
include heta

theorem volume_inkSpotsD2_ne_top :
    volume (inkSpotsD2 Gamma xi eta) ≠ ∞ := by
  apply ne_of_lt
  apply lt_of_le_of_lt (measure_mono (by
      intro z hz
      rw [inkSpotsD2] at hz
      rcases mem_iUnion.1 hz with ⟨q, hz⟩
      rcases mem_iUnion.1 hz with ⟨hq, hz⟩
      exact inkSpotsQ2_subset_windAmbient heta hq hz))
  apply Bornology.IsBounded.measure_lt_top
  exact (Metric.isBounded_Ioo 0 (1 + 4 / eta)).prod
    (by
      apply (isCompact_velocityClosedCube (0 : PDE.Vec d) 1).isBounded.subset
      intro v hv i
      exact le_of_lt (hv i))

/-- Krylov--Safonov, Lemma 2.3 (wind): the clipped first enlargements are controlled
by the forward stacks. -/
theorem volume_inkSpotsD1_toReal_le_one_add_eta_mul_D2 (heta1 : eta < 1) :
    (volume (inkSpotsD1 Gamma xi)).toReal ≤
      (1 + eta) * (volume (inkSpotsD2 Gamma xi eta)).toReal := by
  have hreal := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (volume_inkSpotsD2_ne_top Gamma xi eta heta)) (show volume (inkSpotsD1 Gamma xi) ≤ ENNReal.ofReal (1 + eta) * volume (inkSpotsD2 Gamma xi eta) from by
        rw [volume_eq_lintegral_timeSection _ (isOpen_inkSpotsD1 Gamma xi).measurableSet,
          volume_eq_lintegral_timeSection _ (measurableSet_inkSpotsD2 Gamma xi eta)]
        calc
          (∫⁻ v, volume (timeSection (inkSpotsD1 Gamma xi) v)) ≤
              ∫⁻ v, ENNReal.ofReal (1 + eta) *
                volume (timeSection (inkSpotsD2 Gamma xi eta) v) :=
            lintegral_mono (volume_timeSection_inkSpotsD1_le_one_add_eta_mul_D2 Gamma xi eta heta heta1)
          _ = ENNReal.ofReal (1 + eta) *
              ∫⁻ v, volume (timeSection (inkSpotsD2 Gamma xi eta) v) :=
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top)
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith)] at hreal
  exact hreal

end

end

/-!
# Selection geometry for parabolic ink spots

This module proves the purely geometric selected-box step in the
Krylov--Safonov crawling-of-ink-spots argument.  In particular, it contains
the exact shrinking density transfer and extracts a genuine forward-box
crossing from the strict large-outside alternative.  It has no PDE, crossing,
measurability, or countability hypothesis.
-/

theorem inkSpots_closedSourceBox_subset_closedUnitBox d q
    (hR : 0 < q.radius) (hq : inkSpotsSourceBox q ⊆ inkSpotsUnitBox d) :
    parabolicClosedBox 1 q.radius q.baseTime q.center ⊆
      parabolicClosedBox 1 1 0 0 := by
  rw [← (closure_parabolicBox_of_pos (d := d) (vartheta := (1 : Real))
    (r := q.radius) (t0 := q.baseTime) (v0 := q.center)
    (by norm_num) hR), ← (closure_parabolicBox_of_pos (d := d) (vartheta := (1 : Real))
    (r := 1) (t0 := 0) (v0 := (0 : PDE.Vec d))
    (by norm_num) (by norm_num))]
  exact closure_mono hq

section
variable {d : ℕ}

private theorem strictDense_source_bounds {Gamma}
    {xi} {q : InkSpotsBox d} (hq : inkSpotsStrictDense Gamma xi q) :
    0 ≤ q.baseTime ∧ q.baseTime + q.radius ^ 2 ≤ 1 ∧
      ∀ i, |q.center i| + q.radius ≤ 1 := by
  have hclosed := inkSpots_closedSourceBox_subset_closedUnitBox d q hq.1 hq.2.1
  have hterminal : (q.baseTime + q.radius ^ 2, q.center) ∈
      parabolicClosedBox 1 q.radius q.baseTime q.center := by
    rw [mem_parabolicClosedBox_iff]
    refine ⟨?_, ?_, fun i => ?_⟩
    · nlinarith [sq_nonneg q.radius]
    · norm_num
    · simp [hq.1.le]
  have hterminalUnit := hclosed hterminal
  rw [mem_parabolicClosedBox_iff] at hterminalUnit
  have hplus : (q.baseTime, q.center + q.radius • (1 : PDE.Vec d)) ∈
      parabolicClosedBox 1 q.radius q.baseTime q.center := by
    rw [mem_parabolicClosedBox_iff]
    refine ⟨le_rfl, ?_, ?_⟩
    · nlinarith [sq_nonneg q.radius]
    · intro i
      simp only [Pi.add_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul]
      simp [abs_of_nonneg hq.1.le]
  have hminus : (q.baseTime, q.center - q.radius • (1 : PDE.Vec d)) ∈
      parabolicClosedBox 1 q.radius q.baseTime q.center := by
    rw [mem_parabolicClosedBox_iff]
    refine ⟨le_rfl, ?_, ?_⟩
    · nlinarith [sq_nonneg q.radius]
    · intro i
      simp only [Pi.sub_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul]
      simp [abs_of_nonneg hq.1.le]
  have hplusUnit := hclosed hplus
  have hminusUnit := hclosed hminus
  rw [mem_parabolicClosedBox_iff] at hplusUnit hminusUnit
  refine ⟨hplusUnit.1, by norm_num at hterminalUnit ⊢; exact hterminalUnit.2.1, ?_⟩
  intro i
  have hp := hplusUnit.2.2 i
  have hm := hminusUnit.2.2 i
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.one_apply,
    smul_eq_mul, Pi.zero_apply, sub_zero] at hp hm
  have hp' := (le_abs_self _).trans hp
  have hm' := (neg_le_abs _).trans hm
  have habs : |q.center i| ≤ 1 - q.radius := by
    rw [abs_le]
    constructor <;> linarith
  linarith

theorem parabolicBox_subset_closed {vartheta r t0}
    {v0 : PDE.Vec d} :
    parabolicBox vartheta r t0 v0 ⊆ parabolicClosedBox vartheta r t0 v0 := by
  intro z hz
  rw [mem_parabolicBox_iff] at hz
  rw [mem_parabolicClosedBox_iff]
  exact ⟨hz.1.le, hz.2.1.le, fun i => (hz.2.2 i).le⟩

private theorem inkSpotsQ3_subset_positive_unit
    {Gamma} {xi eta zeta} {q}
    (heta : 0 < eta) (hzeta : 0 < zeta) (hzeta1 : zeta < 1)
    (hq : inkSpotsStrictDense Gamma xi q) :
    inkSpotsQ3 eta zeta q ⊆ Ioi 0 ×ˢ velocityCube (0 : PDE.Vec d) 1 := by
  rintro z hz
  rcases mem_inkSpotsQ3_iff.mp hz with ⟨y, hy, hyz⟩
  rcases mem_inkSpotsQ2_iff.mp hy with ⟨hyleft, hyright, hycenter, hyunit⟩
  obtain ⟨hbase, hterminal, hcenter⟩ := strictDense_source_bounds hq
  subst z
  constructor
  · have hstart : 0 < q.baseTime + q.radius ^ 2 := by
      nlinarith [sq_pos_of_pos hq.1]
    have hypos := hstart.trans hyleft
    have hrewrite :
        inkSpotsTerminalTime eta q - zeta ^ 2 *
            (inkSpotsTerminalTime eta q - y.1) =
          (1 - zeta ^ 2) * inkSpotsTerminalTime eta q + zeta ^ 2 * y.1 := by
      ring
    change 0 < inkSpotsTerminalTime eta q - zeta ^ 2 *
      (inkSpotsTerminalTime eta q - y.1)
    rw [hrewrite]
    refine add_pos (mul_pos (sub_pos.mpr (by nlinarith)) ?_) (mul_pos (sq_pos_of_pos hzeta) hypos)
    linarith
  · intro i
    have hcabs : |q.center i| < 1 := by
      nlinarith [hcenter i, hq.1]
    have hrewrite : q.center i + zeta * (y.2 i - q.center i) =
        (1 - zeta) * q.center i + zeta * y.2 i := by ring
    change |q.center i + zeta * (y.2 i - q.center i) - 0| < 1
    simp [sub_zero]
    rw [hrewrite]
    calc
      |(1 - zeta) * q.center i + zeta * y.2 i| ≤
          |(1 - zeta) * q.center i| + |zeta * y.2 i| := abs_add_le _ _
      _ = (1 - zeta) * |q.center i| + zeta * |y.2 i| := by
        rw [abs_mul, abs_mul, abs_of_nonneg (by linarith), abs_of_pos hzeta]
      _ < (1 - zeta) * 1 + zeta * 1 := by
        have hleft :=
          mul_lt_mul_of_pos_left hcabs (sub_pos.mpr hzeta1)
        have hright :=
          mul_lt_mul_of_pos_left (by
            simpa only [Pi.zero_apply, sub_zero] using hyunit i) hzeta
        linarith
      _ = 1 := by ring

end

private theorem volume_closed_unit_slab_toReal d c (hc : 0 ≤ c) :
    (volume (Icc 1 (1 + c) ×ˢ velocityCube (0 : PDE.Vec d) 1)).toReal =
      c * (volume (inkSpotsUnitBox d)).toReal := by
  have hunit : (volume (inkSpotsUnitBox d)).toReal = (2 : Real) ^ d := by
    simpa [inkSpotsUnitBox] using
      volume_parabolicBox_toReal (d := d) (vartheta := 1)
        (r := 1) (t₀ := 0) (v₀ := 0)
        (by norm_num) (by norm_num)
  calc
    (volume (Icc 1 (1 + c) ×ˢ velocityCube (0 : PDE.Vec d) 1)).toReal =
        (volume (Icc 1 (1 + c))).toReal *
          (volume (velocityCube 0 1)).toReal := by
      rw [Measure.volume_eq_prod, MeasureTheory.Measure.prod_prod, ENNReal.toReal_mul]
    _ = c * (2 : Real) ^ d := by
      rw [Real.volume_Icc, ENNReal.toReal_ofReal (by linarith),
        volume_velocityCube_toReal (by norm_num : (0 : Real) ≤ 1)]
      ring
    _ = c * (volume (inkSpotsUnitBox d)).toReal := by rw [hunit]

/-- The source box obtained by retaining its base and centre and shrinking its
radius by `alpha`. -/
def inkSpotsShrunkSourceBox {d : Nat} (alpha : Real) (q : InkSpotsBox d) :
    InkSpotsBox d :=
  { radius := alpha * q.radius
    baseTime := q.baseTime
    center := q.center }

section
variable (d : ℕ)

/-- The volume of a shrunk source box has the exact parabolic scaling factor. -/
theorem volume_inkSpotsSourceBox_shrunk_toReal alpha (q : InkSpotsBox d)
    (halpha : 0 ≤ alpha) (hR : 0 ≤ q.radius) :
    (volume (inkSpotsSourceBox (inkSpotsShrunkSourceBox alpha q))).toReal =
      alpha ^ (d + 2) * (volume (inkSpotsSourceBox q)).toReal := by
  change (volume (parabolicBox 1 (alpha * q.radius) q.baseTime q.center)).toReal =
    alpha ^ (d + 2) *
      (volume (parabolicBox 1 q.radius q.baseTime q.center)).toReal
  rw [volume_parabolicBox_toReal_eq_parabolicScaling
      (vartheta := 1) (t₀ := q.baseTime)
      (v₀ := q.center) (by norm_num) (mul_nonneg halpha hR),
    volume_parabolicBox_toReal_eq_parabolicScaling
      (vartheta := 1) (t₀ := q.baseTime) (v₀ := q.center)
      (by norm_num) hR]
  ring

/-- Strict density `a` on a source box transfers to strict density `a^2` on
the selected shrunk source box. -/
theorem inkSpotsStrictDense_shrunkSourceBox Gamma a alpha
    (q : InkSpotsBox d)
    (ha0 : 0 < a) (ha1 : a < 1)
    (halpha : alpha = (1 + a) ^ (-(1 / ((d : Real) + 2))))
    (hq : inkSpotsStrictDense Gamma a q) :
    inkSpotsStrictDense Gamma (a ^ 2) (inkSpotsShrunkSourceBox alpha q) := by
  have halpha0 : 0 < alpha := by
    rw [halpha]
    exact Real.rpow_pos_of_pos (by linarith) _
  have halpha1 : alpha < 1 := by
    rw [halpha]
    apply Real.rpow_lt_one_of_one_lt_of_neg
    · linarith
    · exact neg_lt_zero.mpr (one_div_pos.mpr (by positivity))
  let Q := inkSpotsSourceBox q
  let Q' := inkSpotsSourceBox (inkSpotsShrunkSourceBox alpha q)
  have hsub : inkSpotsSourceBox (inkSpotsShrunkSourceBox alpha q) ⊆ inkSpotsSourceBox q := by
    intro z hz
    rcases z with ⟨t, v⟩
    rw [mem_inkSpotsSourceBox_iff] at hz ⊢
    change q.baseTime < t ∧
      t < q.baseTime + (alpha * q.radius) ^ 2 ∧
        v ∈ velocityCube q.center (alpha * q.radius) at hz
    refine ⟨hz.1, ?_, ?_⟩
    · have hfactor : alpha ^ 2 ≤ 1 := by nlinarith
      have hsquare : (alpha * q.radius) ^ 2 ≤ q.radius ^ 2 := by
        calc
          (alpha * q.radius) ^ 2 = alpha ^ 2 * q.radius ^ 2 := by ring
          _ ≤ 1 * q.radius ^ 2 :=
            mul_le_mul_of_nonneg_right hfactor (sq_nonneg q.radius)
          _ = q.radius ^ 2 := by ring
      nlinarith [hz.2.1, hsquare]
    · intro i
      have hi := hz.2.2 i
      have hR : 0 < q.radius := by
        rcases (mul_pos_iff.mp (lt_of_le_of_lt (abs_nonneg (v i - q.center i)) hi)) with h | h
        · exact h.2
        · exact False.elim ((not_lt_of_ge halpha0.le) h.1)
      exact hi.trans_le (by simpa using mul_le_mul_of_nonneg_right halpha1.le hR.le)
  have hQfinite : volume (inkSpotsSourceBox q) ≠ ∞ := by
    apply measure_ne_top_of_subset
      (parabolicBox_subset_closed (d := d)
        (r := q.radius) (t0 := q.baseTime) (v0 := q.center))
    exact (isCompact_parabolicClosedBox 1 q.radius q.baseTime q.center).measure_ne_top
  have hQ'finite := measure_ne_top_of_subset hsub hQfinite
  have hQGammafinite : volume (Q ∩ Gamma) ≠ ∞ :=
    measure_ne_top_of_subset inter_subset_left hQfinite
  have hQ'measurable : MeasurableSet Q' := by
    exact measurableSet_parabolicBox 1 (alpha * q.radius) q.baseTime q.center
  have hratio := by
    exact volume_inkSpotsSourceBox_shrunk_toReal d alpha q halpha0.le hq.1.le
  have hnum : a + alpha ^ (d + 2) - 1 = a ^ 2 * alpha ^ (d + 2) := by
    rw [(show alpha ^ (d + 2) = (1 + a)⁻¹ from by
        have hbase : 0 < 1 + a := by linarith
        have hden : (d : Real) + 2 ≠ 0 := by positivity
        calc
          alpha ^ (d + 2) = (1 + a) ^
              (-(1 / ((d : Real) + 2)) * (d + 2 : Real)) := by
            rw [halpha, ← Real.rpow_natCast, ← Real.rpow_mul hbase.le]
            congr 1
            simp
          _ = (1 + a) ^ (-1 : Real) := by
            congr 1
            field_simp [hden]
          _ = (1 + a)⁻¹ := Real.rpow_neg_one _)]
    have hden : 1 + a ≠ 0 := by linarith
    field_simp [hden]
    ring
  have hinter : Q ∩ Q' = Q' := inter_eq_right.mpr hsub
  have hGammaInter : (Q ∩ Gamma) ∩ Q' = Q' ∩ Gamma := by
    ext z
    constructor
    · rintro ⟨⟨hzQ, hzGamma⟩, hzQ'⟩
      exact ⟨hzQ', hzGamma⟩
    · rintro ⟨hzQ', hzGamma⟩
      exact ⟨⟨hsub hzQ', hzGamma⟩, hzQ'⟩
  have hQdecomp := by
    simpa [Measure.real, hinter] using
      (measureReal_inter_add_diff (μ := volume) (s := Q) hQ'measurable hQfinite)
  have hGammaDecomp := by
    simpa [Measure.real, hGammaInter] using
      (measureReal_inter_add_diff (μ := volume)
        hQ'measurable hQGammafinite)
  have hresidualLe : (volume ((Q ∩ Gamma) \ Q')).toReal ≤
      (volume (Q \ Q')).toReal :=
    ENNReal.toReal_mono (measure_ne_top_of_subset diff_subset hQfinite) (measure_mono (by
      rintro z ⟨hz, hzQ'⟩
      exact ⟨hz.1, hzQ'⟩))
  have hstrict := hq.2.2
  have hQnonneg : 0 ≤ (volume Q).toReal := ENNReal.toReal_nonneg
  have hresult : a ^ 2 * (volume Q').toReal < (volume (Q' ∩ Gamma)).toReal := by nlinarith
  refine ⟨mul_pos halpha0 hq.1, (fun z hz => hq.2.1 (hsub hz)), ?_⟩
  exact hresult

/-- A strict large-outside volume alternative contains a strict dense source
box whose forward enlargement contains a point at the time `1 + c`. -/
theorem exists_inkSpotsQ2_crossing_of_volume_outside Gamma a eta zeta c
    (hc : 0 < c)
    (heta0 : 0 < eta) (heta1 : eta < 1)
    (hzeta0 : 0 < zeta) (hzeta1 : zeta < 1)
    (houtside : c * (volume (inkSpotsUnitBox d)).toReal <
      (volume (inkSpotsD3 Gamma a eta zeta \ inkSpotsUnitBox d)).toReal) :
    ∃ q, ∃ w,
      inkSpotsStrictDense Gamma a q ∧ (1 + c, w) ∈ inkSpotsQ2 eta q := by
  have hslabFinite : volume (Icc 1 (1 + c) ×ˢ velocityCube (0 : PDE.Vec d) 1) ≠ ∞ := by
    apply measure_ne_top_of_subset
      (show Icc 1 (1 + c) ×ˢ velocityCube (0 : PDE.Vec d) 1 ⊆
          parabolicClosedBox c 1 1 0 by
        intro z hz
        rw [mem_parabolicClosedBox_iff]
        exact ⟨hz.1.1, by simpa using hz.1.2, fun i => (hz.2 i).le⟩)
    exact (isCompact_parabolicClosedBox c 1 1 (0 : PDE.Vec d)).measure_ne_top
  have hexists : ∃ z ∈ inkSpotsD3 Gamma a eta zeta, 1 + c < z.1 := by
    by_contra hnone
    push_neg at hnone
    have hsubset : inkSpotsD3 Gamma a eta zeta \ inkSpotsUnitBox d ⊆
        Icc 1 (1 + c) ×ˢ velocityCube (0 : PDE.Vec d) 1 := by
      rintro z ⟨hzD3, hznotunit⟩
      have hzambient := (show inkSpotsD3 Gamma a eta zeta ⊆ Ioi 0 ×ˢ velocityCube (0 : PDE.Vec d) 1 from by
          intro z hz
          rw [inkSpotsD3] at hz
          rcases Set.mem_iUnion.mp hz with ⟨q, hz⟩
          rcases Set.mem_iUnion.mp hz with ⟨hq, hzq⟩
          exact inkSpotsQ3_subset_positive_unit heta0 hzeta0 hzeta1 hq hzq) hzD3
      refine ⟨?_, hzambient.2⟩
      constructor
      · by_contra hlt
        apply hznotunit
        rw [inkSpotsUnitBox, mem_parabolicBox_iff]
        grind
      · exact hnone z hzD3
    have hmeasure := ENNReal.toReal_mono hslabFinite (measure_mono hsubset)
    rw [volume_closed_unit_slab_toReal d c hc.le] at hmeasure
    exact (not_lt_of_ge hmeasure) houtside
  rcases hexists with ⟨z, hzD3, hzlarge⟩
  rw [inkSpotsD3] at hzD3
  rcases Set.mem_iUnion.mp hzD3 with ⟨q, hzD3⟩
  rcases Set.mem_iUnion.mp hzD3 with ⟨hq, hzQ3⟩
  rcases mem_inkSpotsQ3_iff.mp hzQ3 with ⟨y, hyQ2, hyz⟩
  rcases mem_inkSpotsQ2_iff.mp hyQ2 with ⟨hyleft, hyright, hycenter, hyunit⟩
  obtain ⟨hbase, hsourceTerminal, hcenter⟩ := strictDense_source_bounds hq
  refine ⟨q, y.2, hq, ?_⟩
  rw [mem_inkSpotsQ2_iff]
  refine ⟨?_, ?_, hycenter, hyunit⟩
  · linarith
  · have hgap := sub_pos.mpr hyright
    refine hzlarge.trans ?_
    rw [← hyz]
    dsimp [inkSpotsContraction]
    rw [inkSpotsTerminalTime_eq] at hgap
    nlinarith [mul_pos (sq_pos_of_pos hzeta0) hgap]

end

end HypoellipticAleksandrov.Parabolic
