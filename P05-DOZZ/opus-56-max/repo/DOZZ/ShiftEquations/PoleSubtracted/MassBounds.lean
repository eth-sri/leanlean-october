module

public import DOZZ.ShiftEquations.PoleSubtracted.Masses
public import DOZZ.GMC.SharpMoments.SeibergWeight
public import DOZZ.Statements.ShiftEquations.TwoPoleWindow
public import DOZZ.Statements.Hypergeom.PlanarDifferenceKernel

public section

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

namespace DOZZ.Proofs

theorem ofReal_div_le_one_aux {t u : ℝ} (hu : 0 < u) (h : t ≤ u) :
    ENNReal.ofReal t / ENNReal.ofReal u ≤ 1 := by
  rw [← ENNReal.ofReal_div_of_pos hu]
  exact ENNReal.ofReal_le_one.mpr ((div_le_one₀ hu).mpr h)

variable {γ η : ℝ} {s : Set ℂ} {a : ℝ} {c : ℝ≥0∞} (hγ : 0 < γ) {x : ℂ} (n : ℕ) (μ : Measure ℂ)

/-- A set integral of a product of two pointwise-bounded factors is at most the product of the
bounds times the measure of the set. -/
theorem setLIntegral_mul_le_aux {f g : ℂ → ℝ≥0∞} {d : ℝ≥0∞} (hs : MeasurableSet s) (hf : ∀ x ∈ s, f x ≤ c) (hg : ∀ x ∈ s, g x ≤ d) :
    ∫⁻ x in s, f x * g x ∂μ ≤ c * d * μ s := (setLIntegral_mono' hs fun x hx => mul_le_mul' (hf x hx) (hg x hx)).trans_eq (by simp)

/-- The integral of the pole weight over any set is at most the total mass at zero charge. -/
theorem setLIntegral_poleWeight_le_aux :
    ∫⁻ x in s, poleWeight γ η x ∂μ ≤
      poleTotalMass γ 0 (2 / γ + η) (2 / γ - η) μ := by
  grind [poleTotalMass_eq, zeroTilt_zero, setLIntegral_le_lintegral]

/-- A uniform bound `c` for the zero tilt on `C_n` bounds the cutoff tilted mass by `c` times the
total mass at zero charge. -/
theorem cutoffTiltedMass_le_mul_total_aux (h : ∀ x ∈ cutoffRegion n, zeroTilt γ a x ≤ c) :
    cutoffTiltedMass γ η a n μ ≤
      c * poleTotalMass γ 0 (2 / γ + η) (2 / γ - η) μ := (setLIntegral_mono' (measurableSet_cutoffRegion n) fun x hx => mul_le_mul' (h x hx) le_rfl).trans ((lintegral_const_mul _ (measurable_poleWeight γ η)).trans_le (mul_le_mul' le_rfl (setLIntegral_poleWeight_le_aux   μ)))

include hγ

/-- On the closed unit disk the pole weight is at most `1`. -/
theorem poleWeight_le_one_of_norm_le_one (hη : 0 ≤ η) (hηγ : η ≤ 2 / γ) (hx : ‖x‖ ≤ 1) : poleWeight γ η x ≤ 1 := by
  have hnp : normPlus x = 1 := max_eq_left hx
  have h1 : 1 ≤ ‖x - 2‖ := by
      have h := norm_sub_le x (x - 2)
      rw [sub_sub_cancel] at h
      have h2 : ‖(2 : ℂ)‖ = 2 := by simp
      linarith
  have h2 : 1 ≤ ‖x + 2‖ := by
      have h := norm_sub_le (x + 2) x
      rw [add_sub_cancel_left] at h
      have h2 : ‖(2 : ℂ)‖ = 2 := by simp
      linarith
  exact (mul_le_mul' (ENNReal.rpow_le_one (ofReal_div_le_one_aux (by linarith) (by linarith)) (by positivity)) (ENNReal.rpow_le_one (ofReal_div_le_one_aux (by linarith) (by linarith)) (by positivity))).trans_eq (mul_one 1)

/-- On `C_n` the zero tilt is at most `e^{γ a⁺ n}`. -/
theorem zeroTilt_le_exp_max (hx : x ∈ cutoffRegion n) : zeroTilt γ a x ≤ ENNReal.ofReal (Real.exp (γ * max a 0 * n)) := by
  rcases le_total a 0 with ha | ha
  · rw [max_eq_right ha]
    refine (zeroTilt_le_one  _ _ hγ ha).trans ?_
    simp
  · rw [max_eq_left ha]
    have hxn  := hx
    have hpos  := norm_pos_of_mem_cutoffRegion _ hx
    have hn1  := Real.one_le_exp (Nat.cast_nonneg n)
    have hratio : ENNReal.ofReal (normPlus x) / ENNReal.ofReal ‖x‖ ≤
        ENNReal.ofReal (Real.exp n) := by
      rw [← ENNReal.ofReal_div_of_pos hpos]
      refine ENNReal.ofReal_le_ofReal ((div_le_iff₀ hpos).mpr (max_le (Eq.trans_le (by simp [← Real.exp_add]) (mul_le_mul_of_nonneg_left hxn (by positivity))) ?_))
      · nlinarith
    unfold zeroTilt
    rw [ENNReal.rpow_eq_pow]
    exact (ENNReal.rpow_le_rpow hratio (by positivity)).trans_eq ((ENNReal.ofReal_rpow_of_pos (Real.exp_pos _)).trans (by
  rw [← Real.exp_mul]
  ring_nf))

omit hγ

/-- Off the poles the pole weight is the two-point Coulomb weight. -/
theorem poleWeight_eq_coulombWeight (hx2 : x ≠ 2) (hx2' : x ≠ -2) :
    poleWeight γ η x = coulombWeight γ ![2 / γ + η, 2 / γ - η] ![2, -2] 0 x := by
  unfold poleWeight coulombWeight
  rw [Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, sub_neg_eq_add, mul_zero,
    ENNReal.rpow_eq_pow, ENNReal.rpow_zero, mul_one, ENNReal.ofReal_div_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hx2)),
    ENNReal.ofReal_div_of_pos (norm_pos_iff.mpr fun h => hx2' (add_eq_zero_iff_eq_neg.mp h))]

/-- The local mass is at most the total mass at zero charge. -/
theorem localMass_le_totalMass :
    poleLocalMass γ (2 / γ + η) (2 / γ - η) μ ≤
      poleTotalMass γ 0 (2 / γ + η) (2 / γ - η) μ := by
  grind [poleLocalMass_eq, setLIntegral_poleWeight_le_aux]

include hγ

/-- A nonpositive zero charge does not increase the mass. -/
theorem cutoffTiltedMass_le_totalMass_zero (ha : a ≤ 0) :
    cutoffTiltedMass γ η a n μ ≤ poleTotalMass γ 0 (2 / γ + η) (2 / γ - η) μ := by
  have h := cutoffTiltedMass_le_mul_total_aux (η := η) n μ
    fun x _ => zeroTilt_le_one (x := x) _ _ hγ ha
  grind

/-- Every cutoff tilted mass is at most `e^{γ a⁺ n}` times the total mass at zero charge. -/
theorem cutoffTiltedMass_le_exp_mul_totalMass_zero :
    cutoffTiltedMass γ η a n μ ≤
      ENNReal.ofReal (Real.exp (γ * max a 0 * n)) *
        poleTotalMass γ 0 (2 / γ + η) (2 / γ - η) μ :=
  cutoffTiltedMass_le_mul_total_aux n μ fun _ => zeroTilt_le_exp_max hγ _

end DOZZ.Proofs
