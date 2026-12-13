module

public import HypoellipticAleksandrov.Measure.InkSpots
public import HypoellipticAleksandrov.Parabolic.SourceDensityNearOne
public import Mathlib.Algebra.Order.Archimedean.Basic

/-!
# Scalar constants for positive parabolic density descent

This module records the explicit real parameters used in the finite density
descent of Krylov--Safonov Lemma 3.3.  It is deliberately independent of the
parabolic geometry, measure argument, and analytic density-to-point result.
-/

@[expose] public noncomputable section

namespace HypoellipticAleksandrov.Parabolic

/-- The explicit slack in the positive-density descent. -/
def positiveDensityEta (a : ℝ) : ℝ :=
  min (1 / 2) ((a ^ (-(1 / 2 : ℝ)) - 1) / 2)

/-- The terminal contraction parameter in Lemma 3.3. -/
def positiveDensityZeta (d : ℕ) (a : ℝ) : ℝ :=
  a ^ (1 / (2 * ((d : ℝ) + 2)))

/-- The normalized aggregate coefficient controlling one density step. -/
def positiveDensityDescentRatio (a eta : ℝ) : ℝ :=
  (1 + eta) * Real.sqrt a

/-- A canonical point strictly between an admissible ratio and one. -/
def positiveDensityQ (L : ℝ) : ℝ :=
  (1 + L) / 2

/-- The finite density sequence for the explicit descent. -/
def positiveDensityBeta (q a : ℝ) (n : ℕ) : ℝ :=
  q ^ n * a ^ 2

private theorem zeta_exponent_mul_dim_add_two d :
    (1 / (2 * (d + 2))) * ((d + 2 : ℕ) : ℝ) = 1 / 2 := by
  rw [Nat.cast_add, Nat.cast_ofNat]
  field_simp

section
variable {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
include ha0 ha1

/-- The chosen slack is positive whenever the initial density lies in `(0, 1)`. -/
theorem positiveDensityEta_pos : 0 < positiveDensityEta a := by
  rw [positiveDensityEta]
  apply lt_min
  · norm_num
  · have hpow : 1 < a ^ (-(1 / 2 : ℝ)) :=
      Real.one_lt_rpow_of_pos_of_lt_one_of_neg ha0 ha1 (by norm_num)
    linarith

end

section
variable (d : ℕ) {a : ℝ} (ha0 : 0 < a)
include ha0

/-- The natural power of the terminal contraction is exactly `sqrt a`. -/
theorem positiveDensityZeta_pow_dim_add_two :
    positiveDensityZeta d a ^ (d + 2) = Real.sqrt a := by
  rw [positiveDensityZeta]
  calc
    (a ^ (1 / (2 * ((d : ℝ) + 2)))) ^ (d + 2) =
        a ^ (1 / (2 * ((d : ℝ) + 2)) * (d + 2 : ℕ)) :=
      (Real.rpow_mul_natCast ha0.le _ _).symm
    _ = a ^ (1 / 2 : ℝ) := by rw [zeta_exponent_mul_dim_add_two]
    _ = Real.sqrt a := (Real.sqrt_eq_rpow a).symm

/-- The inverse integer power of the contraction is exactly `(sqrt a)⁻¹`. -/
theorem positiveDensityZeta_zpow_neg_dim_add_two :
    positiveDensityZeta d a ^ (-((d : ℤ) + 2)) = (Real.sqrt a)⁻¹ := by
  have hindex : -((d : ℤ) + 2) = -((d + 2 : ℕ) : ℤ) := by simp
  rw [hindex, zpow_neg, zpow_natCast, positiveDensityZeta_pow_dim_add_two d ha0]

end

/-- A positive slack gives a positive normalized descent ratio. -/
theorem positiveDensityDescentRatio_pos {a eta}
    (ha0 : 0 < a) (heta0 : 0 < eta) :
    0 < positiveDensityDescentRatio a eta := by
  rw [positiveDensityDescentRatio]
  positivity

section
variable {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
include ha0 ha1

/-- The canonical eta choice gives a strictly subunit descent ratio. -/
theorem positiveDensityCanonicalRatio_lt_one :
    positiveDensityDescentRatio a (positiveDensityEta a) < 1 := by
      have hs0 := Real.sqrt_pos.2 ha0
      have hs1 : Real.sqrt a < 1 := by
        nlinarith [Real.sq_sqrt ha0.le]
      have heta : positiveDensityEta a ≤ (Real.sqrt a)⁻¹ / 2 - 1 / 2 := by
        rw [positiveDensityEta, show a ^ (-(1 / 2 : ℝ)) = (Real.sqrt a)⁻¹ from by
            rw [Real.sqrt_eq_rpow, ← Real.rpow_neg ha0.le]]
        calc
          min (1 / 2) (((Real.sqrt a)⁻¹ - 1) / 2) ≤
              ((Real.sqrt a)⁻¹ - 1) / 2 := min_le_right _ _
          _ = (Real.sqrt a)⁻¹ / 2 - 1 / 2 := by ring
      calc
        (1 + positiveDensityEta a) * Real.sqrt a ≤
            (1 + ((Real.sqrt a)⁻¹ / 2 - 1 / 2)) * Real.sqrt a :=
          mul_le_mul_of_nonneg_right (by linarith) hs0.le
        _ = (1 + Real.sqrt a) / 2 := by
          field_simp [hs0.ne']
          ring
        _ < 1 := by linarith

end

/-- The midpoint ratio lies strictly between a positive subunit ratio and one. -/
theorem positiveDensityQ_bounds {L}
    (hL0 : 0 < L) (hL1 : L < 1) :
    0 < L ∧ L < positiveDensityQ L ∧ positiveDensityQ L < 1 := by
  rw [positiveDensityQ]
  constructor
  · exact hL0
  constructor <;> linarith

open MeasureTheory Set
open scoped ENNReal Topology

/-!
# Positive source-aware density-to-point bounds

This file implements the finite source-aware density descent in the uniform
inhomogeneous Harnack route.  All source errors are measured on the original
unit parabolic box.
-/

private theorem unit_high_measurable
    {d} {U} {u : TimeVelocity d → Real}
    (hclosed : parabolicClosedBox 1 1 0 0 ⊆ U)
    (hu : ContDiffOn Real 2 u U) :
    MeasurableSet (inkSpotsUnitBox d ∩ {z | 1 ≤ u z}) := by
  have hboxU : inkSpotsUnitBox d ⊆ U := by
    intro z hz
    apply hclosed
    rw [inkSpotsUnitBox, mem_parabolicBox_iff] at hz
    rw [mem_parabolicClosedBox_iff]
    exact ⟨hz.1.le, hz.2.1.le, fun i => (hz.2.2 i).le⟩
  have hlow := measurableSet_parabolicBox_inter_lt_one_of_contDiffOn d U u hboxU hu
  have hdiff : inkSpotsUnitBox d \ (inkSpotsUnitBox d ∩ {z | u z < 1}) =
      inkSpotsUnitBox d ∩ {z | 1 ≤ u z} := by
    ext z
    simp only [mem_diff, mem_inter_iff, mem_setOf_eq]
    constructor
    · rintro ⟨hz, hnot⟩
      exact ⟨hz, le_of_not_gt fun hlt => hnot ⟨hz, hlt⟩⟩
    · rintro ⟨hz, hlevel⟩
      simp_all
  rw [← hdiff]
  exact (measurableSet_parabolicBox 1 1 0 (0 : PDE.Vec d)).diff hlow

private theorem inkSpotsD3_finite
    d (Gamma : Set (TimeVelocity d)) xi eta zeta
    (heta0 : 0 < eta) (hzeta0 : 0 < zeta) (hzeta1 : zeta < 1) :
    volume (inkSpotsD3 Gamma xi eta zeta) ≠ ∞ := by
  apply measure_ne_top_of_subset
    (show inkSpotsD3 Gamma xi eta zeta ⊆
        parabolicClosedBox (1 + 4 / eta) 1 0 0 by
      intro z hz
      rw [inkSpotsD3] at hz
      rcases Set.mem_iUnion.mp hz with ⟨q, hz⟩
      rcases Set.mem_iUnion.mp hz with ⟨hq, hzq⟩
      rcases mem_inkSpotsQ3_iff.mp hzq with ⟨y, hy, rfl⟩
      rcases mem_inkSpotsQ2_iff.mp hy with ⟨hyleft, hyright, hycenter, hyunit⟩
      have hRle : q.radius ≤ 1 := by
        have hclosed := inkSpots_closedSourceBox_subset_closedUnitBox d q hq.1 hq.2.1
        have htop : (q.baseTime + q.radius ^ 2, q.center) ∈
            parabolicClosedBox 1 q.radius q.baseTime q.center := by
          rw [mem_parabolicClosedBox_iff]
          exact ⟨by linarith [sq_nonneg q.radius], by norm_num, fun i => by simp [hq.1.le]⟩
        have hbottom : (q.baseTime, q.center) ∈
            parabolicClosedBox 1 q.radius q.baseTime q.center := by
          rw [mem_parabolicClosedBox_iff]
          exact ⟨le_rfl, by nlinarith [sq_nonneg q.radius], fun i => by simp [hq.1.le]⟩
        have htop' := hclosed htop
        have hbottom' := hclosed hbottom
        rw [mem_parabolicClosedBox_iff] at htop' hbottom'
        norm_num at htop' hbottom'
        nlinarith [sq_nonneg (q.radius - 1)]
      rw [mem_parabolicClosedBox_iff]
      constructor
      · have hbase : 0 ≤ q.baseTime := by
          have hbottom : (q.baseTime, q.center) ∈
              parabolicClosedBox 1 q.radius q.baseTime q.center := by
            rw [mem_parabolicClosedBox_iff]
            exact ⟨le_rfl, by nlinarith [sq_nonneg q.radius], fun i => by simp [hq.1.le]⟩
          have := (inkSpots_closedSourceBox_subset_closedUnitBox d q hq.1 hq.2.1) hbottom
          rw [mem_parabolicClosedBox_iff] at this
          exact this.1
        have hypos :=
          (add_pos_of_nonneg_of_pos hbase (sq_pos_of_pos hq.1)).trans hyleft
        have hzetaSq : zeta ^ 2 < 1 := by nlinarith
        have hrewrite : inkSpotsTerminalTime eta q - zeta ^ 2 *
            (inkSpotsTerminalTime eta q - y.1) =
            (1 - zeta ^ 2) * inkSpotsTerminalTime eta q + zeta ^ 2 * y.1 := by ring
        change 0 ≤ inkSpotsTerminalTime eta q - zeta ^ 2 *
          (inkSpotsTerminalTime eta q - y.1)
        rw [hrewrite]
        refine (add_pos (mul_pos (sub_pos.mpr hzetaSq) ?_)
          (mul_pos (sq_pos_of_pos hzeta0) hypos)).le
        exact add_pos (add_pos_of_nonneg_of_pos hbase (sq_pos_of_pos hq.1))
          (div_pos (mul_pos (by norm_num) (sq_pos_of_pos hq.1)) heta0)
      constructor
      · dsimp [inkSpotsContraction]
        have hterminal : q.baseTime + q.radius ^ 2 ≤ 1 := by
          have htop : (q.baseTime + q.radius ^ 2, q.center) ∈
              parabolicClosedBox 1 q.radius q.baseTime q.center := by
            rw [mem_parabolicClosedBox_iff]
            exact ⟨by linarith [sq_nonneg q.radius], by norm_num,
              fun i => by simp [hq.1.le]⟩
          have := (inkSpots_closedSourceBox_subset_closedUnitBox d q hq.1 hq.2.1) htop
          rw [mem_parabolicClosedBox_iff] at this
          norm_num at this
          exact this.2.1
        have hzetaSq := sq_nonneg zeta
        have hR2 : q.radius ^ 2 ≤ 1 := by simpa using
          (sq_le_sq₀ hq.1.le (by norm_num : (0 : ℝ) ≤ 1)).2 hRle
        have hspan : 4 * q.radius ^ 2 / eta ≤ 4 / eta := by
          apply (div_le_div_iff_of_pos_right heta0).mpr
          nlinarith
        have hT : inkSpotsTerminalTime eta q ≤ 1 + 4 / eta := by
          rw [inkSpotsTerminalTime_eq]
          linarith
        simpa using (sub_le_self _ (mul_nonneg hzetaSq (sub_nonneg.mpr hyright.le))).trans hT
      · intro i
        dsimp [inkSpotsContraction]
        have hyabs : |y.2 i| < 1 := by simpa only [Pi.zero_apply, sub_zero] using hyunit i
        have hcenter : |q.center i| + q.radius ≤ 1 := by
          have hclosed := inkSpots_closedSourceBox_subset_closedUnitBox d q hq.1 hq.2.1
          have hp : (q.baseTime, q.center + q.radius • (1 : PDE.Vec d)) ∈
              parabolicClosedBox 1 q.radius q.baseTime q.center := by
            rw [mem_parabolicClosedBox_iff]
            refine ⟨le_rfl, by nlinarith [sq_nonneg q.radius], ?_⟩
            intro j
            simp [abs_of_nonneg hq.1.le]
          have hm : (q.baseTime, q.center - q.radius • (1 : PDE.Vec d)) ∈
              parabolicClosedBox 1 q.radius q.baseTime q.center := by
            rw [mem_parabolicClosedBox_iff]
            refine ⟨le_rfl, by nlinarith [sq_nonneg q.radius], ?_⟩
            intro j
            simp [abs_of_nonneg hq.1.le]
          have hp' := hclosed hp
          have hm' := hclosed hm
          rw [mem_parabolicClosedBox_iff] at hp' hm'
          have hplus := by
            have := (le_abs_self _).trans (hp'.2.2 i)
            simpa using this
          have hminus : -(q.center i - q.radius) ≤ 1 := by
            simpa using (neg_le_abs _).trans (hm'.2.2 i)
          have habs : |q.center i| ≤ 1 - q.radius := by
            rw [abs_le]
            constructor <;> linarith
          linarith
        have hcabs : |q.center i| < 1 := by linarith [hq.1]
        have hrewrite : q.center i + zeta * (y.2 i - q.center i) =
            (1 - zeta) * q.center i + zeta * y.2 i := by ring
        rw [sub_zero, hrewrite]
        exact (calc
          |(1 - zeta) * q.center i + zeta * y.2 i| ≤
              |(1 - zeta) * q.center i| + |zeta * y.2 i| := abs_add_le _ _
          _ = (1 - zeta) * |q.center i| + zeta * |y.2 i| := by
            rw [abs_mul, abs_mul, abs_of_pos (sub_pos.mpr hzeta1), abs_of_pos hzeta0]
          _ < (1 - zeta) * 1 + zeta * 1 := by gcongr
          _ = 1 := by ring).le)
  exact (isCompact_parabolicClosedBox (1 + 4 / eta) 1 0 (0 : PDE.Vec d)).measure_ne_top

section
variable (d : ℕ) (hd : 0 < d) (lam : Real) (hlam : 0 < lam) (Lam : Real) (hlamLam : lam ≤ Lam)
include hd hlam hlamLam

/-- One source-faithful crawling-of-ink-spots descent step. -/
private theorem source_density_descent_step
    a eta zeta L beta₂ beta₁ g₂ C₂ C₀
    (ha0 : 0 < a) (ha1 : a < 1)
    (heta0 : 0 < eta) (heta1 : eta < 1)
    (hzeta0 : 0 < zeta) (hzeta1 : zeta < 1)
    (hL0 : 0 < L)
    (hfactor : a * (1 + eta) * zeta ^ (-((d : Int) + 2)) = L)
    (hstep : beta₂ < beta₁ / L)
    (hC₂ : 0 ≤ C₂) (hC₀ : 0 ≤ C₀)
    (hseed : SourceDensityToPoint d lam Lam (a ^ 2) (1 / 2) C₀)
    (hprev : SourceDensityToPoint d lam Lam beta₂ g₂ C₂)
    (hg₂0 : 0 < g₂) (hg₂1 : g₂ < 1) :
    ∃ g C, 0 < g ∧ g < 1 ∧ 0 ≤ C ∧
      SourceDensityToPoint d lam Lam beta₁ g C := by
  let c : Real := beta₁ / L - beta₂
  have hc : 0 < c := by linarith
  obtain ⟨h₃, C₃, hh₃, hC₃, hcap₃⟩ :=
    exists_inkSpotsQ3_source_density_cap d hd lam hlam Lam hlamLam a eta zeta C₀
      ha0 ha1 heta0 heta1 hzeta0 hzeta1 hC₀ hseed
  obtain ⟨hs, Cs, hhs, hCs, hcaps⟩ :=
    exists_selected_inkSpots_source_density_cap d hd lam hlam Lam hlamLam a eta c C₀
      ha0 ha1 heta0 heta1 hc hC₀ hseed
  let g : Real := min (1 / 2) (min (h₃ * g₂ / 2) hs)
  let C : Real := max C₀ (max C₂ (max C₃ Cs))
  refine ⟨g, C, lt_min (by norm_num) (lt_min (div_pos (mul_pos hh₃ hg₂0) (by norm_num)) hhs), by
    calc
      g ≤ 1 / 2 := min_le_left _ _
      _ < 1 := by norm_num, by positivity, ?_⟩
  intro U B F u hU hclosed hB hu hF hnonneg hFnonneg hlower hupper hsuper hdensity v hv
  let Gamma := inkSpotsUnitBox d ∩ {z | 1 ≤ u z}
  have hGamma := unit_high_measurable hclosed hu
  have hQmeas : MeasurableSet (inkSpotsUnitBox d) := measurableSet_parabolicBox 1 1 0 0
  have hQfinite := volume_parabolicBox_one_ne_top d
  have hQnonneg : 0 ≤ (volume (inkSpotsUnitBox d)).toReal := ENNReal.toReal_nonneg
  change _ ≤ (volume Gamma).toReal at hdensity
  by_cases hlarge : a * (volume (inkSpotsUnitBox d)).toReal ≤ (volume Gamma).toReal
  · have ha2 : a ^ 2 ≤ a := by nlinarith [mul_nonneg ha0.le (sub_nonneg.mpr ha1.le)]
    have hseedDensity :=
      le_trans (mul_le_mul_of_nonneg_right ha2 hQnonneg) hlarge
    have hseed' := hseed.mono_error (by
      change C₀ ≤ max C₀ (max C₂ (max C₃ Cs))
      exact le_max_left _ _)
    exact (min_le_left _ _).trans (hseed'.apply U B F u hU hclosed hB hu hF hnonneg
      hFnonneg hlower hupper hsuper
      hseedDensity v hv)
  have haggregate := volume_Gamma_le_inkSpotsD3 d Gamma a eta zeta hGamma (fun _ hz => hz.1)
    ⟨ha0, ha1⟩ ⟨heta0, heta1⟩ ⟨hzeta0, hzeta1⟩ (lt_of_not_ge hlarge)
  rw [hfactor] at haggregate
  let D := inkSpotsD3 Gamma a eta zeta
  have hDfinite := inkSpotsD3_finite d Gamma a eta zeta heta0 hzeta0 hzeta1
  have hLbeta : L * beta₂ < beta₁ := by
    rw [lt_div_iff₀ hL0] at hstep
    simpa [mul_comm] using hstep
  have hscaled : L * (beta₂ * (volume (inkSpotsUnitBox d)).toReal) ≤
      L * (volume D).toReal := by
    calc
      L * (beta₂ * (volume (inkSpotsUnitBox d)).toReal) =
          L * beta₂ * (volume (inkSpotsUnitBox d)).toReal := by ring
      _ ≤ beta₁ * (volume (inkSpotsUnitBox d)).toReal :=
        mul_le_mul_of_nonneg_right hLbeta.le hQnonneg
      _ ≤ (volume Gamma).toReal := hdensity
      _ ≤ L * (volume D).toReal := haggregate
  have hDstrong : beta₁ / L * (volume (inkSpotsUnitBox d)).toReal ≤
      (volume D).toReal := by
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ hL0).mpr
    calc
      beta₁ * (volume (inkSpotsUnitBox d)).toReal ≤ (volume Gamma).toReal := hdensity
      _ ≤ L * (volume D).toReal := by simpa using haggregate
      _ = (volume D).toReal * L := by ring
  by_cases hsmall : (volume (D \ inkSpotsUnitBox d)).toReal ≤
      c * (volume (inkSpotsUnitBox d)).toReal
  · have hdecomp := by
      simpa [Measure.real] using
        measureReal_inter_add_diff hQmeas hDfinite
    have hcapDensity : beta₂ * (volume (inkSpotsUnitBox d)).toReal ≤
        (volume (D ∩ inkSpotsUnitBox d)).toReal := by linarith
    have hDcap : ∀ z ∈ D ∩ inkSpotsUnitBox d,
        h₃ ≤ u z + C₃ * parabolicLpNormOn d F (parabolicBox 1 1 0 0) := by
      intro z hz
      dsimp [D] at hz
      rw [inkSpotsD3] at hz
      rcases Set.mem_iUnion.mp hz.1 with ⟨q, hzq⟩
      rcases Set.mem_iUnion.mp hzq with ⟨hq, hzq⟩
      exact hcap₃ U B F u hU hclosed hB hu hF hnonneg hFnonneg hlower hupper hsuper q hq z
        ⟨hzq, hz.2⟩
    by_cases herror : h₃ / 2 ≤ C₃ * parabolicLpNormOn d F (parabolicBox 1 1 0 0)
    · have huv := by
        have htargetClosed : (1, v) ∈ closure (parabolicBox 1 1 0 0) := by
          rw [closure_parabolicBox_of_pos (by norm_num) (by norm_num)]
          rw [mem_parabolicClosedBox_iff]
          exact ⟨by norm_num, by norm_num, fun i => (hv i).trans (by norm_num)⟩
        have hmaps : MapsTo u (parabolicBox 1 1 0 0) (Ici 0) := by
          intro y hy
          exact hnonneg y hy
        have himage :=
          ((contDiffAt_of_contDiffOn_of_isOpen hU hu (by
            apply hclosed
            rw [← closure_parabolicBox_of_pos (by norm_num) (by norm_num)]
            exact htargetClosed)).continuousAt).continuousWithinAt.mem_closure htargetClosed hmaps
        simpa using himage
      have hC₃C := by
        exact (le_max_left C₃ Cs).trans
          ((le_max_right C₂ (max C₃ Cs)).trans (le_max_right C₀ (max C₂ (max C₃ Cs))))
      have htarget : g ≤ u (1, v) + C * parabolicLpNormOn d F
          (parabolicBox 1 1 0 0) := by
        have hnorm : 0 ≤ parabolicLpNormOn d F (parabolicBox 1 1 0 0) := ENNReal.toReal_nonneg
        calc
          g ≤ h₃ * g₂ / 2 := min_le_right _ _ |>.trans (min_le_left _ _)
          _ ≤ h₃ / 2 := by
            have : h₃ * g₂ < h₃ := by
              nlinarith [mul_pos hh₃ (sub_pos.mpr hg₂1)]
            linarith
          _ ≤ C₃ * parabolicLpNormOn d F (parabolicBox 1 1 0 0) := herror
          _ ≤ C * parabolicLpNormOn d F (parabolicBox 1 1 0 0) := by gcongr
          _ ≤ u (1, v) + C * parabolicLpNormOn d F (parabolicBox 1 1 0 0) := by linarith
      exact htarget
    · have hsmallError :=
        lt_of_not_ge herror
      let k : Real := 2 / h₃
      have hk0 : 0 < k := div_pos (by norm_num) hh₃
      have hsubset : D ∩ inkSpotsUnitBox d ⊆
          inkSpotsUnitBox d ∩ {z | 1 ≤ k • u z} := by
        rintro z ⟨hzD, hzQ⟩
        refine ⟨hzQ, ?_⟩
        have hzcap := hDcap z ⟨hzD, hzQ⟩
        have hpoint : h₃ ≤ 2 * u z := by nlinarith [hzcap, hsmallError]
        calc
          1 = h₃ / h₃ := by field_simp [hh₃.ne']
          _ ≤ 2 * u z / h₃ := (div_le_div_iff_of_pos_right hh₃).mpr hpoint
          _ = 2 / h₃ * u z := by field_simp [hh₃.ne']
      have hnormalizedDensity :=
        hcapDensity.trans (ENNReal.toReal_mono (measure_ne_top_of_subset inter_subset_left hQfinite) (measure_mono hsubset))
      have hprev' := hprev.apply U B (k • F) (k • u) hU hclosed hB
        (by fun_prop)
        (by fun_prop)
        (fun z hz => mul_nonneg hk0.le (hnonneg z hz))
        (fun z hz => mul_nonneg hk0.le (hFnonneg z hz))
        hlower hupper (by
            intro z hz
            rw [parabolicOperator_const_smul]
            change _ ≥ -(k * F z)
            rw [← mul_neg]
            exact mul_le_mul_of_nonneg_left (hsuper z hz) (LT.lt.le hk0))
        hnormalizedDensity v hv
      rw [show parabolicLpNormOn d (k • F) (parabolicBox 1 1 0 0) = k * parabolicLpNormOn d F (parabolicBox 1 1 0 0) from by
          unfold parabolicLpNormOn parabolicELpNormOn
          rw [eLpNorm_const_smul, ENNReal.toReal_mul]
          simp [Real.enorm_of_nonneg hk0.le, ENNReal.toReal_ofReal hk0.le]] at hprev'
      change g₂ ≤ _ at hprev'
      have hC₂C := (le_max_left C₂ (max C₃ Cs)).trans (le_max_right C₀ (max C₂ (max C₃ Cs)))
      have hmain : h₃ * g₂ / 2 ≤ u (1, v) + C₂ *
          parabolicLpNormOn d F (parabolicBox 1 1 0 0) := by
        have hfactor : h₃ / 2 * k = 1 := by
          dsimp [k]
          field_simp [hh₃.ne']
        calc
          h₃ * g₂ / 2 = h₃ / 2 * g₂ := by ring
          _ ≤ h₃ / 2 * (k * u (1, v) + C₂ * (k *
              parabolicLpNormOn d F (parabolicBox 1 1 0 0))) :=
            mul_le_mul_of_nonneg_left hprev' (by positivity)
          _ = h₃ / 2 * k * u (1, v) + C₂ * (h₃ / 2 * k) *
              parabolicLpNormOn d F (parabolicBox 1 1 0 0) := by ring
          _ = u (1, v) + C₂ * parabolicLpNormOn d F
              (parabolicBox 1 1 0 0) := by rw [hfactor]; ring
      refine (min_le_right _ _ |>.trans (min_le_left _ _)).trans (hmain.trans ?_)
      have hnorm : 0 ≤ parabolicLpNormOn d F (parabolicBox 1 1 0 0) :=
        ENNReal.toReal_nonneg
      simpa using
        add_le_add_left (mul_le_mul_of_nonneg_right hC₂C hnorm) (u (1, v))
  have houtside := lt_of_not_ge hsmall
  obtain ⟨q, w, hq, hcross⟩ :=
    exists_inkSpotsQ2_crossing_of_volume_outside d Gamma a eta zeta c hc heta0 heta1
      hzeta0 hzeta1 (houtside)
  have hterminal := hcaps U B F u hU hclosed hB hu hF hnonneg hFnonneg hlower hupper hsuper
    q w hq hcross v hv
  have hCsC := by
    exact (le_max_right C₃ Cs).trans
      ((le_max_right C₂ (max C₃ Cs)).trans (le_max_right C₀ (max C₂ (max C₃ Cs))))
  apply (min_le_right _ _ |>.trans (min_le_right _ _)).trans
  apply hterminal.trans
  have hnorm : 0 ≤ parabolicLpNormOn d F (parabolicBox 1 1 0 0) :=
    ENNReal.toReal_nonneg
  simpa using
    (add_le_add_left (mul_le_mul_of_nonneg_right hCsC hnorm) (u (1, v)))

/-- Krylov--Safonov's finite source-aware descent upgrades the near-one
density relation to every positive density threshold. -/
theorem exists_sourceDensityToPoint_positive beta
    (hbeta0 : 0 < beta) (hbeta1 : beta < 1) :
    ∃ g C, 0 < g ∧ g < 1 ∧ 0 ≤ C ∧
      SourceDensityToPoint d lam Lam beta g C := by
  obtain ⟨b, hb0, hb1, C₀, hC₀, hseed⟩ :=
    exists_sourceDensityToPoint_near_one d hd lam hlam Lam hlamLam (1 / 2)
      (by norm_num) (by norm_num)
  let a := Real.sqrt b
  have ha0 := Real.sqrt_pos.2 hb0
  have ha1 := (Real.sqrt_lt' (by norm_num : (0 : Real) < 1)).mpr (by simpa using hb1)
  have hC₀ := hC₀.le
  have hseed : SourceDensityToPoint d lam Lam (a ^ 2) (1 / 2) C₀ := by
    rw [Real.sq_sqrt hb0.le]
    exact hseed
  let eta := positiveDensityEta a
  let zeta := positiveDensityZeta d a
  let L := positiveDensityDescentRatio a eta
  let q := positiveDensityQ L
  have hL0 := positiveDensityDescentRatio_pos ha0 (positiveDensityEta_pos ha0 ha1)
  obtain ⟨-, hLq, hq1⟩ := positiveDensityQ_bounds hL0 (positiveDensityCanonicalRatio_lt_one ha0 ha1)
  have hq0 := hL0.trans hLq
  have hdescent : ∀ n : Nat, ∃ g C, 0 < g ∧ g < 1 ∧ 0 ≤ C ∧
      SourceDensityToPoint d lam Lam (positiveDensityBeta q a n) g C := by
    intro n
    induction n with
    | zero =>
        refine ⟨1 / 2, C₀, by norm_num, by norm_num, hC₀, ?_⟩
        simpa [positiveDensityBeta] using hseed
    | succ n ih =>
        obtain ⟨g₂, C₂, hg₂0, hg₂1, hC₂, hprev⟩ := ih
        apply source_density_descent_step d hd lam hlam Lam hlamLam a eta zeta L
          (positiveDensityBeta q a n) (positiveDensityBeta q a (n + 1)) g₂ C₂ C₀
          ha0 ha1 (positiveDensityEta_pos ha0 ha1) (by
              have hetaHalf : positiveDensityEta a ≤ 1 / 2 := min_le_left _ _
              linarith) (Real.rpow_pos_of_pos ha0 _) (show positiveDensityZeta d a < 1 from by
              rw [positiveDensityZeta]
              apply Real.rpow_lt_one ha0.le ha1
              positivity) hL0 (show a * (1 + eta) * positiveDensityZeta d a ^ (-((d : ℤ) + 2)) = positiveDensityDescentRatio a eta from by
              rw [positiveDensityZeta_zpow_neg_dim_add_two d ha0, positiveDensityDescentRatio]
              have hs0 := Real.sqrt_pos.2 ha0
              calc
                a * (1 + eta) * (Real.sqrt a)⁻¹ =
                    Real.sqrt a ^ 2 * (1 + eta) * (Real.sqrt a)⁻¹ := by
                  rw [Real.sq_sqrt ha0.le]
                _ = (1 + eta) * Real.sqrt a := by field_simp [hs0.ne'])
          (by
            rw [lt_div_iff₀ hL0]
            rw [mul_comm]
            have hterm : 0 < q ^ n * a ^ 2 := by positivity
            rw [positiveDensityBeta, pow_succ]
            calc
              L * (q ^ n * a ^ 2) < q * (q ^ n * a ^ 2) :=
                mul_lt_mul_of_pos_right hLq hterm
              _ = q ^ n * q * a ^ 2 := by ring) hC₂ hC₀ hseed hprev hg₂0 hg₂1
  obtain ⟨N, hN⟩ :
    ∃ N, positiveDensityBeta (positiveDensityQ (positiveDensityDescentRatio a (positiveDensityEta a))) a N < beta := by
    let q := positiveDensityQ (positiveDensityDescentRatio a (positiveDensityEta a))
    have ha2 := sq_pos_of_pos ha0
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (div_pos hbeta0 ha2) hq1
    refine ⟨N + 1, (show positiveDensityBeta q a (N + 1) < positiveDensityBeta q a N from by
        have hterm : 0 < q ^ N * a ^ 2 := by positivity
        rw [positiveDensityBeta, pow_succ]
        calc
          q ^ N * q * a ^ 2 = q * (q ^ N * a ^ 2) := by ring
          _ < 1 * (q ^ N * a ^ 2) := mul_lt_mul_of_pos_right hq1 hterm
          _ = q ^ N * a ^ 2 := by ring).trans ?_⟩
    exact (lt_div_iff₀ ha2).mp hN
  obtain ⟨g, C, hg0, hg1, hC, hNrel⟩ := hdescent N
  let g' := min g (1 - beta)
  refine ⟨g', C, ?_, ((min_le_right _ _).trans_lt (sub_lt_self 1 hbeta0)), hC,
    fun U B F u hU hclosed hB hu hF hnonneg hFnonneg hlower hupper hsuper hdensity v hv => (min_le_left g (1 - beta)).trans ((SourceDensityToPoint.mono_density (LT.lt.le hN) hNrel).apply U B F u hU hclosed hB hu hF hnonneg hFnonneg hlower hupper
      hsuper hdensity v hv)⟩
  bound

end

/-!
# Source-aware parabolic level growth

This module turns a source-aware density-to-point relation into the supplied
upper-bound level-growth inequality on a literal physical parabolic box.
-/

section
variable {d : ℕ}

private theorem parabolicOperator_const_sub B
    c u (z : TimeVelocity d) :
    parabolicOperator B (fun y ↦ c - u y) z = -parabolicOperator B u z := by
  calc
    parabolicOperator B (c - u ·) z =
        parabolicOperator B (-u · + c) z := by ring
    _ = parabolicOperator B (-u ·) z :=
      parabolicOperator_add_const B (-u ·) c z
    _ = -parabolicOperator B u z := parabolicOperator_neg B u z

/-- A supplied `SourceDensityToPoint` relation yields raw-equation source-aware level growth
on a physical box. -/
theorem source_level_growth_of_low_set_density {lam Lam beta g C}
    (hdtp : SourceDensityToPoint d lam Lam beta g C)
    {R nu t0 M} {v0}
    (hR : 0 < R) (hnu : 0 < nu) (hg : g < 1)
    U B
    F u (hU : IsOpen U)
    (hclosed : parabolicClosedBox 1 R t0 v0 ⊆ U)
    (hB : IsContinuousCoefficientOn B U) (hu : ContDiffOn Real 2 u U)
    (hF : ContinuousOn F U)
    (hlower : HasLowerEllipticityOn lam B (parabolicBox 1 R t0 v0))
    (hupper : HasUpperEllipticityOn Lam B (parabolicBox 1 R t0 v0))
    (heq : ∀ z ∈ parabolicBox 1 R t0 v0,
      parabolicOperator B u z = F z)
    (hM : ∀ z ∈ parabolicClosedBox 1 R t0 v0, u z ≤ M)
    (htop : nu ≤ u (t0 + R ^ 2, v0))
    (hdensity : beta * (volume
      (parabolicBox 1 R t0 v0)).toReal ≤
      (volume
        (parabolicBox 1 R t0 v0 ∩ {z | u z ≤ nu / 2})).toReal) :
    nu * ((2 - g) / (2 * (1 - g))) ≤
      M + (C / (1 - g)) * R ^ (d / ((d : Real) + 1)) *
        parabolicLpNormOn d F (parabolicBox 1 R t0 v0) := by
  let Q := parabolicBox 1 R t0 v0
  let Qclosed := parabolicClosedBox 1 R t0 v0
  let D := M - nu / 2
  let w := fun z ↦ (M - u z) / D
  let Fabs := fun z ↦ |F z| / D
  have hnuM := htop.trans (hM _ (by
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · nlinarith [sq_nonneg R]
      · apply le_of_eq
        ring
      · intro i
        simp
        exact hR.le))
  have hD : 0 < D := by
    dsimp [D]
    linarith
  have hQsubset : Q ⊆ Qclosed := parabolicBox_subset_closed
  have hFmem : MemLp F (parabolicExponent d) (volume.restrict Q) := by
    have hKcompact := isCompact_parabolicClosedBox 1 R t0 v0
    have hFK := hF.mono hclosed
    have hKmeas := hKcompact.measurableSet
    letI : IsFiniteMeasure (volume.restrict (parabolicClosedBox 1 R t0 v0)) :=
      ⟨by
        rw [Measure.restrict_apply_univ]
        exact hKcompact.measure_lt_top⟩
    obtain ⟨A, hA⟩ := hKcompact.exists_bound_of_continuousOn hFK
    have hKmem : MemLp F (parabolicExponent d) (volume.restrict (parabolicClosedBox 1 R t0 v0)) := by
      refine MemLp.of_bound (hFK.aestronglyMeasurable hKmeas) A ?_
      filter_upwards [ae_restrict_mem hKmeas] with z hz
      exact hA z hz
    exact hKmem.mono_measure (Measure.restrict_mono_set volume hQsubset)
  have hwnonneg : IsNonnegativeOn w Q := by
    intro z hz
    exact div_nonneg (sub_nonneg.mpr (hM z (hQsubset hz))) hD.le
  have hFabsnonneg : IsNonnegativeOn Fabs Q := by
    intro z _hz
    bound
  have hwregular : ContDiffOn Real 2 w U := (contDiffOn_const.sub hu).div_const D
  have hFabscontinuous := hF.abs.div_const D
  have hwsuper : IsParabolicSupersolutionOn B (-Fabs ·) w Q := by
    intro z hz
    have hoperator : parabolicOperator B (fun y ↦ (M - u y) / D) z =
        D⁻¹ * (-parabolicOperator B u z) := by
      calc
        parabolicOperator B (fun y ↦ (M - u y) / D) z =
            parabolicOperator B (D⁻¹ • fun y ↦ M - u y) z := by
          congr 1
          funext y
          simp
          ring
        _ = D⁻¹ * parabolicOperator B (M - u ·) z :=
          parabolicOperator_const_smul B D⁻¹ (M - u ·) z
        _ = D⁻¹ * (-parabolicOperator B u z) := by
          rw [parabolicOperator_const_sub]
    rw [hoperator, heq z hz]
    have hquotient :=
      (div_le_div_iff_of_pos_right hD).mpr (le_abs_self (F z))
    calc
      -(|F z| / D) ≤ -(F z / D) := neg_le_neg hquotient
      _ = D⁻¹ * (-F z) := by field_simp [hD.ne']
  have hlow : Q ∩ {z | u z ≤ nu / 2} ⊆ Q ∩ {z | 1 ≤ w z} := by
    intro z hz
    refine ⟨hz.1, ?_⟩
    apply (le_div_iff₀ hD).mpr
    dsimp [D]
    have huz : u z ≤ nu / 2 := hz.2
    linarith
  have hsuperclosed : Q ∩ {z | 1 ≤ w z} ⊆ Qclosed := fun _ hz ↦ hQsubset hz.1
  have hwdensity :=
    hdensity.trans (ENNReal.toReal_mono
      (ne_top_of_le_ne_top (isCompact_parabolicClosedBox 1 R t0 v0).measure_ne_top
        (measure_mono hsuperclosed)) (measure_mono hlow))
  have hpoint := by
    simpa using hdtp.scaled hR one_pos U B Fabs w hU hclosed hB
      hwregular hFabscontinuous hwnonneg hFabsnonneg hlower hupper hwsuper hwdensity
      v0 (show v0 ∈ velocityClosedCube v0 (R / 2) from by
          intro i
          simp
          linarith)
  have hnorm := by
    have habsmem := hFmem.norm
    have hinv := inv_nonneg.mpr hD.le
    calc
      parabolicLpNormOn d (|F ·| / D) Q =
          parabolicLpNormOn d (D⁻¹ • fun z ↦ |F z|) Q := by
        congr 2
        funext z
        simp
        ring
      _ = D⁻¹ * parabolicLpNormOn d (|F ·|) Q := by
        unfold parabolicLpNormOn parabolicELpNormOn
        rw [eLpNorm_const_smul, ENNReal.toReal_mul]
        simp [Real.enorm_of_nonneg hinv, ENNReal.toReal_ofReal hinv]
      _ = D⁻¹ * parabolicLpNormOn d F Q := by
        congr 1
        apply congrArg ENNReal.toReal
        apply eLpNorm_congr_enorm_ae habsmem.aestronglyMeasurable hFmem.aestronglyMeasurable
        filter_upwards [] with z
        simp
  rw [hnorm] at hpoint
  have hmain : g ≤ (M - nu) / D + C * R ^ (d / ((d : Real) + 1)) *
      (D⁻¹ * parabolicLpNormOn d F Q) := hpoint.trans (add_le_add_left (by
        apply (div_le_div_iff_of_pos_right hD).mpr
        linarith) _)
  have hmul : g * D ≤ M - nu + C * R ^ (d / ((d : Real) + 1)) *
      parabolicLpNormOn d F Q := by
    calc
      g * D ≤ ((M - nu) / D + C * R ^ (d / ((d : Real) + 1)) *
          (D⁻¹ * parabolicLpNormOn d F Q)) * D :=
        mul_le_mul_of_nonneg_right hmain hD.le
      _ = M - nu + C * R ^ (d / ((d : Real) + 1)) *
          parabolicLpNormOn d F Q := by
        field_simp [hD.ne']
  have hden' := ne_of_gt (sub_pos.mpr hg)
  rw [← mul_div_assoc]
  apply (div_le_iff₀ (by
    nlinarith)).mpr
  calc
    nu * (2 - g) ≤ 2 * M * (1 - g) +
        2 * C * R ^ (d / ((d : Real) + 1)) * parabolicLpNormOn d F Q := by
      dsimp [D] at hmul
      nlinarith
    _ = (M + C / (1 - g) * R ^ (d / ((d : Real) + 1)) *
        parabolicLpNormOn d F Q) * (2 * (1 - g)) := by
      field_simp [hden']

end

end HypoellipticAleksandrov.Parabolic
