module

public import HypoellipticAleksandrov.Measure.InkSpotsSelection
public import HypoellipticAleksandrov.Parabolic.ForwardPropagationGeometry

/-!
# Cap-to-stack geometry for positive parabolic density

This module isolates the source-specific, purely geometric part of the two
propagation steps in Krylov--Safonov Lemma 3.3.  It deliberately contains no
coefficient, solution, density-to-point, or forward-propagation assertion.
-/

@[expose] public noncomputable section

namespace HypoellipticAleksandrov.Parabolic

open Set
open scoped Topology

section
variable {d : ℕ}

/-- Elementary endpoint and coordinate consequences of source containment. -/
private theorem inkSpots_source_bounds {q}
    (hR : 0 < q.radius)
    (hq : inkSpotsSourceBox q ⊆ inkSpotsUnitBox d) :
    0 ≤ q.baseTime ∧ q.baseTime + q.radius ^ 2 ≤ 1 ∧ q.radius ≤ 1 ∧
      ∀ i, |q.center i| + q.radius ≤ 1 := by
  have hclosed := inkSpots_closedSourceBox_subset_closedUnitBox d q hR hq
  have hcenter : (q.baseTime + q.radius ^ 2, q.center) ∈
      parabolicClosedBox 1 q.radius q.baseTime q.center := by
    rw [mem_parabolicClosedBox_iff]
    refine ⟨?_, ?_, fun i => ?_⟩
    · nlinarith [sq_nonneg q.radius]
    · norm_num
    · simp [hR.le]
  have hcenterUnit := hclosed hcenter
  rw [mem_parabolicClosedBox_iff] at hcenterUnit
  have hplus : (q.baseTime, q.center + q.radius • (1 : PDE.Vec d)) ∈
      parabolicClosedBox 1 q.radius q.baseTime q.center := by
    rw [mem_parabolicClosedBox_iff]
    refine ⟨le_rfl, ?_, ?_⟩
    · nlinarith [sq_nonneg q.radius]
    · intro i
      simp only [Pi.add_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul]
      simp [abs_of_nonneg hR.le]
  have hminus : (q.baseTime, q.center - q.radius • (1 : PDE.Vec d)) ∈
      parabolicClosedBox 1 q.radius q.baseTime q.center := by
    rw [mem_parabolicClosedBox_iff]
    refine ⟨le_rfl, ?_, ?_⟩
    · nlinarith [sq_nonneg q.radius]
    · intro i
      simp only [Pi.sub_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul]
      simp [abs_of_nonneg hR.le]
  have hplusUnit := hclosed hplus
  have hminusUnit := hclosed hminus
  rw [mem_parabolicClosedBox_iff] at hplusUnit hminusUnit
  refine ⟨hplusUnit.1, by norm_num at hcenterUnit ⊢; exact hcenterUnit.2.1, ?_, ?_⟩
  · nlinarith [sq_nonneg (q.radius - 1)]
  · intro i
    have hp := hplusUnit.2.2 i
    have hm := hminusUnit.2.2 i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.one_apply,
      smul_eq_mul, Pi.zero_apply, sub_zero] at hp hm
    have hp' :=
      (le_abs_self _).trans hp
    have hm' :=
      (neg_le_abs _).trans hm
    have habs : |q.center i| ≤ 1 - q.radius := by
      rw [abs_le]
      constructor <;> linarith
    linarith

/-- A point of the terminal contraction has the source's strict time and
coordinate bounds. -/
private theorem inkSpotsQ3_bounds {eta zeta} {q}
    {z : TimeVelocity d} (heta : 0 < eta) (hzeta : 0 < zeta) (hzeta1 : zeta < 1)
    (hR : 0 < q.radius)
    (hz : z ∈ inkSpotsQ3 eta zeta q) :
    4 * (1 - zeta ^ 2) * q.radius ^ 2 / eta <
        z.1 - (q.baseTime + q.radius ^ 2) ∧
      z.1 - (q.baseTime + q.radius ^ 2) < 4 * q.radius ^ 2 / eta ∧
      ∀ i, |z.2 i - q.center i| < 3 * zeta * q.radius := by
  rcases hz with ⟨y, hy, hyz⟩
  rcases hy with ⟨⟨hyleft, hyright⟩, hycenter, hyunit⟩
  subst z
  constructor
  · dsimp [inkSpotsContraction, inkSpotsTerminalTime]
    have hsquareOne : zeta ^ 2 < 1 := by nlinarith
    have hspan : 0 < 4 * q.radius ^ 2 / eta := by positivity
    have htime :
        q.baseTime + q.radius ^ 2 + 4 * q.radius ^ 2 / eta -
            zeta ^ 2 * (q.baseTime + q.radius ^ 2 + 4 * q.radius ^ 2 / eta - y.1) -
            (q.baseTime + q.radius ^ 2) =
          (1 - zeta ^ 2) * (4 * q.radius ^ 2 / eta) +
            zeta ^ 2 * (y.1 - (q.baseTime + q.radius ^ 2)) := by ring
    rw [htime]
    have htail : 0 < zeta ^ 2 * (y.1 - (q.baseTime + q.radius ^ 2)) :=
      mul_pos (sq_pos_of_pos hzeta) (by linarith)
    have hfactor : (1 - zeta ^ 2) * (4 * q.radius ^ 2 / eta) =
        4 * (1 - zeta ^ 2) * q.radius ^ 2 / eta := by ring
    rw [hfactor]
    nlinarith
  constructor
  · dsimp [inkSpotsContraction, inkSpotsTerminalTime]
    have hsquareOne : zeta ^ 2 < 1 := by nlinarith
    have htime :
        q.baseTime + q.radius ^ 2 + 4 * q.radius ^ 2 / eta -
            zeta ^ 2 * (q.baseTime + q.radius ^ 2 + 4 * q.radius ^ 2 / eta - y.1) -
            (q.baseTime + q.radius ^ 2) =
          (1 - zeta ^ 2) * (4 * q.radius ^ 2 / eta) +
            zeta ^ 2 * (y.1 - (q.baseTime + q.radius ^ 2)) := by ring
    rw [htime]
    have htail : zeta ^ 2 * (y.1 - (q.baseTime + q.radius ^ 2)) <
        zeta ^ 2 * (4 * q.radius ^ 2 / eta) :=
      mul_lt_mul_of_pos_left (by linarith) (sq_pos_of_pos hzeta)
    nlinarith
  · intro i
    have hi := hycenter i
    dsimp [inkSpotsContraction]
    rw [add_sub_cancel_left]
    rw [abs_mul, abs_of_pos hzeta]
    nlinarith

/-- The positive coordinatewise slack used to enlarge the two relevant
velocity points to a closed propagation rectangle. -/
private def inkSpotsCorridorSlack (kappa : ℝ) (q : InkSpotsBox d)
    (z : TimeVelocity d) (i : Fin d) : ℝ :=
  min (kappa * q.radius / 2)
    (min (1 - |q.center i| - kappa * q.radius)
      (1 - |z.2 i| - kappa * q.radius) / 2)

end

/-- A point of the clipped terminal stack admits a target-dependent physical
corridor suitable for the first propagation use in Lemma 3.3. -/
theorem exists_inkSpotsQ3_forward_corridor
    d eta zeta kappa q
    z
    (heta0 : 0 < eta) (heta1 : eta < 1)
    (hzeta0 : 0 < zeta) (hzeta1 : zeta < 1)
    (hkappa : kappa = min (eta / 4) (1 - zeta))
    (hR : 0 < q.radius)
    (hq : inkSpotsSourceBox q ⊆ inkSpotsUnitBox d)
    (hz : z ∈ inkSpotsQ3 eta zeta q ∩ inkSpotsUnitBox d) :
    ∃ lower upper,
      kappa * q.radius ^ 2 < z.1 - (q.baseTime + q.radius ^ 2) ∧
      z.1 - (q.baseTime + q.radius ^ 2) ≤ kappa⁻¹ * q.radius ^ 2 ∧
      (∀ i, 2 * kappa * q.radius < upper i - lower i ∧
        upper i - lower i ≤ kappa⁻¹ * q.radius) ∧
      (∀ i, lower i + kappa * q.radius ≤ 0 ∧
        0 < upper i - kappa * q.radius) ∧
      (∀ i, lower i + kappa * q.radius < z.2 i - q.center i ∧
        z.2 i - q.center i < upper i - kappa * q.radius) ∧
      parabolicAffine (q.baseTime + q.radius ^ 2) q.center 1 ''
          parabolicClosedRectangle
            (z.1 - (q.baseTime + q.radius ^ 2)) lower upper ⊆
        parabolicClosedBox 1 1 0 0 := by
  obtain ⟨hkappa0, hkappaEta, hkappaZeta, hkappaQuarter⟩ : 0 < kappa ∧ kappa ≤ eta / 4 ∧ kappa ≤ 1 - zeta ∧ kappa < 1 / 4 := by
    rw [hkappa]
    constructor
    · exact lt_min (by positivity) (sub_pos.mpr hzeta1)
    constructor
    · exact min_le_left _ _
    constructor
    · exact min_le_right _ _
    · exact (min_le_left _ _).trans_lt (by nlinarith)
  obtain ⟨htlower, htupper, hzcenter⟩ :=
    inkSpotsQ3_bounds heta0 hzeta0 hzeta1 hR hz.1
  obtain ⟨hbase0, hbase1, hRle, hcenter⟩ := inkSpots_source_bounds hR hq
  have hztime := by
    simpa using
      (mem_parabolicBox_iff.mp hz.2).2.1
  have hzmargin : ∀ i, |z.2 i| < 1 - kappa * q.radius := by
    rcases hz with ⟨hzq3, hzunit⟩
    rcases hzq3 with ⟨y, hy, hyz⟩
    rcases hy with ⟨⟨hyleft, hyright⟩, hycenter, hyunit⟩
    subst z
    obtain ⟨hbase0, hbase1, hRle, hcenter⟩ := inkSpots_source_bounds hR hq
    intro i
    have hrewrite : q.center i + zeta * (y.2 i - q.center i) =
        (1 - zeta) * q.center i + zeta * y.2 i := by ring
    change |q.center i + zeta * (y.2 i - q.center i)| <
      _
    rw [hrewrite]
    have hcenterTerm : (1 - zeta) * |q.center i| ≤
        (1 - zeta) * (1 - q.radius) :=
      mul_le_mul_of_nonneg_left (by
        linarith [hcenter i]) (sub_nonneg.mpr hzeta1.le)
    have hyTerm :=
      mul_lt_mul_of_pos_left (by
        simpa only [Pi.zero_apply, sub_zero] using hyunit i) hzeta0
    calc
      |(1 - zeta) * q.center i + zeta * y.2 i| ≤
          |(1 - zeta) * q.center i| + |zeta * y.2 i| := abs_add_le _ _
      _ = (1 - zeta) * |q.center i| + zeta * |y.2 i| := by
        rw [abs_mul, abs_mul, abs_of_nonneg (by linarith), abs_of_pos hzeta0]
      _ < (1 - zeta) * (1 - q.radius) + zeta * 1 := by
        linarith
      _ ≤ 1 - kappa * q.radius := by
        nlinarith
  let slack := inkSpotsCorridorSlack kappa q z
  let lower := fun i =>
    min 0 (z.2 i - q.center i) - kappa * q.radius - slack i
  let upper := fun i =>
    max 0 (z.2 i - q.center i) + kappa * q.radius + slack i
  have hslack : ∀ i, 0 < slack i ∧ slack i ≤ kappa * q.radius / 2 ∧
      slack i ≤ (1 - |q.center i| - kappa * q.radius) / 2 ∧
      slack i ≤ (1 - |z.2 i| - kappa * q.radius) / 2 := by
    intro i
    dsimp [slack, inkSpotsCorridorSlack]
    have hzMargin : 0 < 1 - |z.2 i| - kappa * q.radius := by
      nlinarith [hzmargin i]
    have hminMargin : 0 < min (1 - |q.center i| - kappa * q.radius)
        (1 - |z.2 i| - kappa * q.radius) :=
      lt_min (by
        nlinarith [hcenter i]) hzMargin
    refine ⟨lt_min (by positivity) (by positivity), min_le_left _ _,
      le_trans (min_le_right _ _)
        ((div_le_div_iff_of_pos_right (by norm_num)).mpr (min_le_left _ _)),
      le_trans (min_le_right _ _)
        ((div_le_div_iff_of_pos_right (by norm_num)).mpr (min_le_right _ _))⟩
  have htimeLower : kappa * q.radius ^ 2 <
      z.1 - (q.baseTime + q.radius ^ 2) := by
    have hgap : kappa < 4 * (1 - zeta ^ 2) / eta := by
      have hrewrite : 4 * (1 - zeta ^ 2) / eta =
          (1 - zeta) * (4 * (1 + zeta) / eta) := by ring
      rw [hrewrite]
      calc
        kappa ≤ 1 - zeta := hkappaZeta
        _ < (1 - zeta) * (4 * (1 + zeta) / eta) := by
          have : 1 < 4 * (1 + zeta) / eta := by
            apply (lt_div_iff₀ heta0).mpr
            nlinarith
          simpa using mul_lt_mul_of_pos_left this (sub_pos.mpr hzeta1)
    calc
      kappa * q.radius ^ 2 <
          4 * (1 - zeta ^ 2) / eta * q.radius ^ 2 :=
        mul_lt_mul_of_pos_right hgap (sq_pos_of_pos hR)
      _ = 4 * (1 - zeta ^ 2) * q.radius ^ 2 / eta := by ring
      _ < z.1 - (q.baseTime + q.radius ^ 2) := htlower
  refine ⟨lower, upper, htimeLower, by
    have hkappaInv : 4 / eta ≤ kappa⁻¹ := by
      rw [le_inv_comm₀ (by positivity) hkappa0]
      have hinv : (4 / eta)⁻¹ = eta / 4 := by
        field_simp
      simpa using hkappaEta
    have : 4 * q.radius ^ 2 / eta ≤ kappa⁻¹ * q.radius ^ 2 := by
      calc
        4 * q.radius ^ 2 / eta = 4 / eta * q.radius ^ 2 := by ring
        _ ≤ kappa⁻¹ * q.radius ^ 2 :=
          mul_le_mul_of_nonneg_right hkappaInv (sq_nonneg q.radius)
    exact htupper.le.trans this, ?_, ?_, ?_, ?_⟩
  · intro i
    have hs := hslack i
    dsimp [lower, upper]
    constructor
    · rw [sub_sub, sub_add_eq_sub_sub]
      have hminmax : min 0 (z.2 i - q.center i) ≤ max 0 (z.2 i - q.center i) :=
        min_le_max
      linarith
    · have hdiff := hzcenter i
      have hsmall : kappa * (3 * zeta + 3 * kappa) < 1 := by
        calc
          kappa * (3 * zeta + 3 * kappa) ≤
              eta / 4 * (3 * zeta + 3 * kappa) := by gcongr
          _ < 1 := by nlinarith [hkappaQuarter]
      have hbound : 3 * zeta + 3 * kappa ≤ kappa⁻¹ := by
        rw [← one_div]
        apply (le_div_iff₀ hkappa0).mpr
        nlinarith [hsmall]
      rcases le_total 0 (z.2 i - q.center i) with hcase | hcase
      · rw [max_eq_right hcase, min_eq_left hcase]
        rw [abs_of_nonneg hcase] at hdiff
        exact (calc
          z.2 i - q.center i + kappa * q.radius + slack i -
              (0 - kappa * q.radius - slack i) =
              z.2 i - q.center i + 2 * kappa * q.radius + 2 * slack i := by ring
          _ < (3 * zeta + 3 * kappa) * q.radius := by
            have : 2 * slack i ≤ kappa * q.radius := by nlinarith [hs.2.1]
            have hrest : 2 * kappa * q.radius + 2 * slack i ≤
                3 * kappa * q.radius := by linarith only [this]
            calc
              z.2 i - q.center i + 2 * kappa * q.radius + 2 * slack i ≤
                  z.2 i - q.center i + 3 * kappa * q.radius :=
                by simpa [add_assoc, add_left_comm, add_comm] using
                  add_le_add_left hrest (z.2 i - q.center i)
              _ < 3 * zeta * q.radius + 3 * kappa * q.radius :=
                by gcongr
              _ = (3 * zeta + 3 * kappa) * q.radius := by ring
          _ ≤ kappa⁻¹ * q.radius :=
            mul_le_mul_of_nonneg_right hbound hR.le).le
      · rw [max_eq_left hcase, min_eq_right hcase]
        rw [abs_of_nonpos hcase] at hdiff
        exact (calc
          0 + kappa * q.radius + slack i -
              (z.2 i - q.center i - kappa * q.radius - slack i) =
              -(z.2 i - q.center i) + 2 * kappa * q.radius + 2 * slack i := by ring
          _ < (3 * zeta + 3 * kappa) * q.radius := by
            have : 2 * slack i ≤ kappa * q.radius := by nlinarith [hs.2.1]
            have hrest : 2 * kappa * q.radius + 2 * slack i ≤
                3 * kappa * q.radius := by linarith only [this]
            calc
              -(z.2 i - q.center i) + 2 * kappa * q.radius + 2 * slack i ≤
                  -(z.2 i - q.center i) + 3 * kappa * q.radius :=
                by simpa [add_assoc, add_left_comm, add_comm] using
                  add_le_add_left hrest (-(z.2 i - q.center i))
              _ < 3 * zeta * q.radius + 3 * kappa * q.radius :=
                by gcongr
              _ = (3 * zeta + 3 * kappa) * q.radius := by ring
          _ ≤ kappa⁻¹ * q.radius :=
            mul_le_mul_of_nonneg_right hbound hR.le).le
  · intro i
    have hs := hslack i
    constructor
    · have hmin : min 0 (z.2 i - q.center i) ≤ 0 := min_le_left _ _
      linarith
    · have hmax : 0 ≤ max 0 (z.2 i - q.center i) := le_max_left _ _
      linarith
  · intro i
    have hs := hslack i
    constructor
    · have hmin : min 0 (z.2 i - q.center i) ≤ z.2 i - q.center i :=
        min_le_right _ _
      linarith
    · have hmax : z.2 i - q.center i ≤ max 0 (z.2 i - q.center i) :=
        le_max_right _ _
      linarith
  · rintro y ⟨x, hx, hxy⟩
    subst y
    rcases hx with ⟨⟨ht0, htz⟩, hv⟩
    rw [mem_parabolicClosedBox_iff]
    refine ⟨?_, ?_, ?_⟩
    · dsimp [parabolicAffine]
      nlinarith [sq_nonneg q.radius]
    · dsimp [parabolicAffine]
      nlinarith
    · intro i
      have hs := hslack i
      have hvi := hv i
      dsimp [parabolicAffine, lower, upper] at hvi ⊢
      have hkappaOne : kappa ≤ 1 := hkappaQuarter.le.trans (by norm_num)
      have hkR :=
        by simpa using
          mul_le_mul_of_nonneg_right hkappaOne hR.le
      have hcenterRoom : kappa * q.radius + slack i ≤ 1 - |q.center i| := by linarith
      have hzRoom : kappa * q.radius + slack i < 1 - |z.2 i| := by linarith
      have hleft : -1 ≤ q.center i +
          (min 0 (z.2 i - q.center i) - kappa * q.radius - slack i) := by
        rcases le_total 0 (z.2 i - q.center i) with hcase | hcase
        · rw [min_eq_left hcase]
          have hcneg : -|q.center i| ≤ q.center i := neg_abs_le _
          linarith
        · rw [min_eq_right hcase]
          have hzneg : -|z.2 i| ≤ z.2 i := neg_abs_le _
          linarith
      have hright : q.center i +
          (max 0 (z.2 i - q.center i) + kappa * q.radius + slack i) ≤ 1 := by
        rcases le_total 0 (z.2 i - q.center i) with hcase | hcase
        · rw [max_eq_right hcase]
          have hzle : z.2 i ≤ |z.2 i| := le_abs_self _
          linarith
        · rw [max_eq_left hcase]
          have hcle : q.center i ≤ |q.center i| := le_abs_self _
          linarith
      rw [abs_le]
      exact ⟨by linarith [hleft, hvi.1], by linarith [hright, hvi.2]⟩

/-- A selected crossing of the second ink-spots enlargement supplies the
fixed physical corridor for propagation to the terminal half-cube. -/
theorem selected_inkSpots_forward_corridor
    (d : Nat) a eta c alpha R0 kappa q
    v w
    (ha0 : 0 < a) (ha1 : a < 1)
    (heta0 : 0 < eta) (heta1 : eta < 1) (hc : 0 < c)
    (halpha : alpha = (1 + a) ^ (-(1 / ((d : Real) + 2))))
    (hR0 : R0 ^ 2 = eta * c / 4) (hR0pos : 0 < R0)
    (hkappa : kappa = (1 - alpha ^ 2) * R0 ^ 2)
    (hR : 0 < q.radius)
    (hq : inkSpotsSourceBox q ⊆ inkSpotsUnitBox d)
    (hv : v ∈ velocityClosedCube (0 : PDE.Vec d) (1 / 2))
    (hcross : (1 + c, w) ∈ inkSpotsQ2 eta q) :
    kappa * q.radius ^ 2 < 1 - (q.baseTime + alpha ^ 2 * q.radius ^ 2) ∧
      1 - (q.baseTime + alpha ^ 2 * q.radius ^ 2) ≤
        kappa⁻¹ * q.radius ^ 2 ∧
      (∀ _i : Fin d, 2 * kappa * q.radius < 1 - (-1) ∧
        1 - (-1) ≤ kappa⁻¹ * q.radius) ∧
      (∀ i, (-1) + kappa * q.radius ≤ q.center i ∧
        q.center i < 1 - kappa * q.radius) ∧
      (∀ i, (-1) + kappa * q.radius < v i ∧
        v i < 1 - kappa * q.radius) ∧
      parabolicClosedRectangle
          (1 - (q.baseTime + alpha ^ 2 * q.radius ^ 2))
          (fun _ => (-1)) (fun _ => 1) ⊆
        (parabolicAffine (q.baseTime + alpha ^ 2 * q.radius ^ 2)
          (0 : PDE.Vec d) 1) ⁻¹' parabolicClosedBox 1 1 0 0 := by
  have hbase : 1 < 1 + a := by linarith
  have hbasePos := lt_trans zero_lt_one hbase
  have hden : 0 < (d : ℝ) + 2 := by positivity
  have hfrac : 2 / ((d : ℝ) + 2) ≤ 1 := by
    apply (div_le_iff₀ hden).mpr
    have hd0 : (0 : ℝ) ≤ d := by positivity
    nlinarith
  have halphaSq : alpha ^ 2 =
      (1 + a) ^ (-(2 / ((d : ℝ) + 2)) ) := by
    rw [halpha, ← Real.rpow_natCast, ← Real.rpow_mul hbasePos.le]
    congr 1
    ring
  have hpow := Real.rpow_le_rpow_of_exponent_le hbase.le (neg_le_neg hfrac)
  rw [← halphaSq] at hpow
  have hinv : (1 / 2) < (1 + a) ^ (-1 : ℝ) := by
    rw [Real.rpow_neg_one]
    rw [← one_div]
    apply (lt_div_iff₀ hbasePos).mpr
    nlinarith
  have halpha0 : 0 < alpha := by
    rw [halpha]
    exact Real.rpow_pos_of_pos hbasePos _
  have halpha1 : alpha < 1 := by
    rw [halpha]
    exact Real.rpow_lt_one_of_one_lt_of_neg hbase (neg_lt_zero.mpr (one_div_pos.mpr hden))
  have halphaHalf := hinv.trans_le hpow
  have hetaLeOne := heta1.le
  have hcNonneg := hc.le
  obtain ⟨hbase0, hbase1, hRle, hcenter⟩ := inkSpots_source_bounds hR hq
  rcases mem_inkSpotsQ2_iff.mp hcross with
    ⟨hcrossLower, hcrossUpper, hcrossCenter, hcrossUnit⟩
  have hspan : c < 4 * q.radius ^ 2 / eta := by
    change 1 + c < q.baseTime + q.radius ^ 2 +
      4 * q.radius ^ 2 / eta at hcrossUpper
    linarith
  have hR0sqLt : R0 ^ 2 < q.radius ^ 2 := by
    rw [hR0]
    nlinarith only [(lt_div_iff₀ heta0).mp hspan, mul_nonneg hcNonneg heta0.le, mul_le_mul_of_nonneg_left hetaLeOne hcNonneg]
  have hR0sqLtOne : R0 ^ 2 < 1 := hR0sqLt.trans_le (by
    have hmul :=
      mul_le_mul_of_nonneg_left hRle hR.le
    nlinarith)
  have hR0ltOne : R0 < 1 := by
    apply (sq_lt_sq₀ hR0pos.le zero_le_one).mp
    simpa using hR0sqLtOne
  have hfactor0 : 0 < 1 - alpha ^ 2 := by
    nlinarith [sq_pos_of_pos halpha0]
  have hkappa0 : 0 < kappa := by
    rw [hkappa]
    exact mul_pos hfactor0 (sq_pos_of_pos hR0pos)
  have hkappaLtR0sq : kappa < R0 ^ 2 := by
    rw [hkappa]
    have hfactorLtOne : 1 - alpha ^ 2 < 1 := by linarith
    nlinarith [mul_pos (sq_pos_of_pos hR0pos) (sub_pos.mpr hfactorLtOne)]
  have hkappaLtHalfR0sq : kappa < (1 / 2) * R0 ^ 2 := by
    rw [hkappa]
    exact mul_lt_mul_of_pos_right (by
      linarith) (sq_pos_of_pos hR0pos)
  have hkappaLtOne :=
    hkappaLtR0sq.trans hR0sqLtOne
  have hkappaLtFactor : kappa < 1 - alpha ^ 2 := by
    rw [hkappa]
    have : R0 ^ 2 < 1 := hR0sqLtOne
    nlinarith [mul_pos hfactor0 (sub_pos.mpr this)]
  have htwoKappaLtR : 2 * kappa < q.radius := by
    have htwoKappaLtR0sq : 2 * kappa < R0 ^ 2 := by
      nlinarith [hkappaLtHalfR0sq]
    have hR0sqLtR0 : R0 ^ 2 < R0 := by
      nlinarith [mul_pos hR0pos (sub_pos.mpr hR0ltOne)]
    exact htwoKappaLtR0sq.trans (hR0sqLtR0.trans (by
      apply (sq_lt_sq₀ hR0pos.le hR.le).mp
      exact hR0sqLt))
  have htimeLeOne : 1 - (q.baseTime + alpha ^ 2 * q.radius ^ 2) ≤ 1 := by
    have hnonneg :=
      mul_nonneg (sq_nonneg alpha) (sq_nonneg q.radius)
    linarith
  refine ⟨by
    have hmain :=
      mul_lt_mul_of_pos_right hkappaLtFactor (sq_pos_of_pos hR)
    have hrewrite : 1 - (q.baseTime + alpha ^ 2 * q.radius ^ 2) =
        1 - (q.baseTime + q.radius ^ 2) +
          (1 - alpha ^ 2) * q.radius ^ 2 := by ring
    rw [hrewrite]
    linarith, htimeLeOne.trans (by
    calc
      1 ≤ q.radius ^ 2 / kappa :=
        (le_div_iff₀ hkappa0).mpr (by
          simpa only [one_mul] using (hkappaLtR0sq.trans hR0sqLt).le)
      _ = kappa⁻¹ * q.radius ^ 2 := by ring), ?_, ?_, ?_, ?_⟩
  · intro i
    constructor
    · have hkapRlt : kappa * q.radius < 1 := by
        calc
          kappa * q.radius < 1 * q.radius :=
            mul_lt_mul_of_pos_right hkappaLtOne hR
          _ ≤ 1 := by simpa using hRle
      norm_num
      linarith
    · norm_num
      calc
        2 ≤ q.radius / kappa :=
          (le_div_iff₀ hkappa0).mpr htwoKappaLtR.le
        _ = kappa⁻¹ * q.radius := by ring
  · intro i
    have hci := hcenter i
    constructor
    · have hkapRle : kappa * q.radius ≤ q.radius := by
        simpa only [one_mul] using
          mul_le_mul_of_nonneg_right hkappaLtOne.le hR.le
      have hcneg : -|q.center i| ≤ q.center i := neg_abs_le _
      linarith only [hci, hkapRle, hcneg]
    · have hkapRlt : kappa * q.radius < q.radius :=
        by simpa only [one_mul] using
          mul_lt_mul_of_pos_right hkappaLtOne hR
      have hcle : q.center i ≤ |q.center i| := le_abs_self _
      linarith only [hci, hkapRlt, hcle]
  · intro i
    have hvi := hv i
    simp only [Pi.zero_apply, sub_zero] at hvi
    have hvneg : -|v i| ≤ v i := neg_abs_le _
    have hvle : v i ≤ |v i| := le_abs_self _
    have hkappaHalf : kappa < (1 / 2) := by
      linarith only [htwoKappaLtR, hRle]
    have hkapRHalf := by
      calc
        kappa * q.radius ≤ kappa * 1 :=
          mul_le_mul_of_nonneg_left hRle hkappa0.le
        _ < 1 / 2 := by simpa only [mul_one] using hkappaHalf
    constructor <;> linarith only [hvi, hvneg, hvle, hkapRHalf]
  · rintro ⟨t, x⟩ hx
    rw [mem_parabolicClosedRectangle_iff] at hx
    change parabolicAffine (q.baseTime + alpha ^ 2 * q.radius ^ 2) 0 1
        (t, x) ∈ parabolicClosedBox 1 1 0 0
    rw [mem_parabolicClosedBox_iff]
    refine ⟨?_, ?_, ?_⟩
    · dsimp [parabolicAffine]
      linarith
    · dsimp [parabolicAffine]
      linarith only [hx.2.1]
    · intro i
      dsimp [parabolicAffine]
      simp only [one_mul, zero_add, sub_zero]
      rw [abs_le]
      exact hx.2.2 i

end HypoellipticAleksandrov.Parabolic
