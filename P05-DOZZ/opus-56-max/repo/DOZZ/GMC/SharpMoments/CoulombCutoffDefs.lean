module

public import DOZZ.GMC.SharpMoments.WeightedLocalSufficiency
public import DOZZ.Statements.Complex.ComplexPolydisc
public import DOZZ.Statements.Hypergeom.PlanarDifferenceKernel
public import DOZZ.Statements.Complex.RealUpperTail
public import DOZZ.Statements.FourPoint.FourPointSExp
public import DOZZ.GMC.Moments.InversionCutoff
public import DOZZ.GMC.SharpMoments.ExteriorScale

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace DOZZ.Proofs

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N : ℕ} {X : Ω → Distr} (γ : ℝ)
  (hX : IsEquatorGFF P X) (partition : GMCChartPartition) (hγ : 0 < γ) (α : Fin N → ℝ) {g ρ : ℝ}
  (z : Fin N → ℂ) (hρ1 : ρ ≤ 1) (hg : 0 < g)

include hρ1 in
/-- On a disk of radius at most one the weighted mass increases with the charge. -/
theorem weightedGmcBallMass_mono_charge {μ : Measure ℂ} (hγ : 0 ≤ γ) (z : ℂ) {α α' : ℝ} (hαα' : α ≤ α') :
    weightedGmcBallMass γ μ α z ρ ≤ weightedGmcBallMass γ μ α' z ρ := by
  apply setLIntegral_mono' Metric.isOpen_ball.measurableSet
  intro x hx
  rw [Metric.mem_ball, dist_eq_norm] at hx
  rw [ENNReal.rpow_eq_pow, ENNReal.rpow_eq_pow]
  exact ENNReal.rpow_le_rpow_of_exponent_ge (ENNReal.ofReal_le_one.mpr (hx.le.trans hρ1)) (by
      have := mul_le_mul_of_nonneg_left hαα' hγ
      linarith)

/-- A positive power is at most one plus any larger power. The name carries the prefix because
`DOZZ.Proofs.ennreal_rpow_le_one_add_rpow` is already declared in
`DOZZ/Brownian/Reflection/MassBlocks.lean`, with the weaker hypothesis `0 ≤ t`. -/
theorem weightedGrid_ennreal_rpow_le_one_add_rpow (x : ℝ≥0∞) {t t' : ℝ} (ht : 0 < t)
    (htt' : t ≤ t') : x ^ t ≤ 1 + x ^ t' := by
  rcases le_or_gt x 1 with hx | hx
  · exact (ENNReal.rpow_le_one hx ht.le).trans le_self_add
  · exact (ENNReal.rpow_le_rpow_of_exponent_le hx.le htt').trans le_add_self

/-- The order kept at charge `b` below both thresholds, after reserving half of the slack `g`. -/
def weightedGrid_order (γ g b : ℝ) : ℝ :=
  min (4 / γ ^ 2) (2 / γ * (Q γ - b)) - g / 2

include hγ hg in
/-- An order with slack `g` below both thresholds at the charge `α` stays below the kept order at
every charge `a'` less than `g * γ / 8` above `α`. -/
theorem weightedGrid_le_order {α a' t : ℝ} (ha' : a' < α + g * γ / 8) (hbulk : t + g ≤ 4 / γ ^ 2) (hins : t + g ≤ 2 / γ * (Q γ - α)) : t ≤ weightedGrid_order γ g a' := by
  unfold weightedGrid_order
  have hstep : 2 / γ * (Q γ - α) ≤ 2 / γ * (Q γ - a') + g / 4 := by
    have h1 : _ * (Q γ - α) ≤ _ * (Q γ - a' + g * γ / 8) :=
      mul_le_mul_of_nonneg_left (by linarith) (show 0 < 2 / γ by positivity).le
    have h2 : 2 / γ * (Q γ - a' + g * γ / 8) = 2 / γ * (Q γ - a') + g / 4 := by
      grind
    linarith
  grind

/-- Rounding up to the grid of mesh `h` moves a real number up by less than `h`. -/
theorem weightedGrid_ceil_mul_bounds {h : ℝ} (hh : 0 < h) (α : ℝ) :
    α ≤  ⌈α / h⌉  * h ∧  ⌈α / h⌉  * h < α + h := by
  have h1 : _ ≤ (⌈α / h⌉ : ℝ) := Int.le_ceil _
  have h2 : (⌈_⌉ : ℝ) < α / h + 1 := Int.ceil_lt_add_one _
  have h3  := div_mul_cancel₀ α hh.ne'
  constructor
  · nlinarith
  nlinarith

/-- The grid summand: the center moment at charge `b` and the kept order when that order is
positive, and zero otherwise. -/
def weightedGrid_term {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (M : Ω → Measure ℂ) (γ ρ g b : ℝ) : ℝ≥0∞ :=
  if 0 < weightedGrid_order γ g b then
    weightedGmcBallMoment P M γ b 0 ρ (weightedGrid_order γ g b) else 0

include hρ1 hγ hg hX in
/-- Uniform bound for weighted local moments at the chart center over charges `|α| ≤ A` and
positive orders with a fixed slack `g` below both thresholds. -/
theorem weightedGmcBallMoment_uniform_center (hγ2 : γ < 2) {M : Ω → Measure ℂ} (hM : IsGMCOf P X γ M) (hρ : 0 < ρ) (A : ℝ) :
    ∃ K , K < ⊤ ∧ ∀ α t , |α| ≤ A → 0 < t → t + g ≤ 4 / γ ^ 2 →
      t + g ≤ 2 / γ * (Q γ - α) → weightedGmcBallMoment P M γ α 0 ρ t ≤ K := by
  let _  := hX.1
  have hh : 0 < g * γ / 8 := by positivity
  obtain ⟨n₀, hn₀⟩ := exists_nat_ge (A / (g * γ / 8) + 1)
  refine ⟨1 + ∑ n ∈ Finset.Icc (-(n₀ : ℤ)) n₀, weightedGrid_term P M γ ρ g ((n : ℝ) * (g * γ / 8)),
    ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top, ENNReal.sum_lt_top.mpr fun n _ =>
 by
      unfold weightedGrid_term
      split_ifs with h
      · grind [weightedGrid_order, weightedGmcBallMoment_lt_top_of_sharp_range]
      simp ⟩, ?_⟩
  · intro α t hα ht hbulk hins
    obtain ⟨h1, h2⟩ := weightedGrid_ceil_mul_bounds hh α
    exact (show weightedGmcBallMoment .. ≤ 1 + weightedGrid_term .. by
        have hto  := weightedGrid_le_order _ hγ hg h2 hbulk hins
        unfold weightedGrid_term
        rw [ite_eq_left (ht.trans_le hto)]
        calc _
            ≤ ∫⁻ ω,  1 + ENNReal.rpow _ (weightedGrid_order ..)  ∂P := by
              refine lintegral_mono fun ω => ?_
              rw [ENNReal.rpow_eq_pow, ENNReal.rpow_eq_pow]
              exact (ENNReal.rpow_le_rpow (weightedGmcBallMass_mono_charge _ hρ1 hγ.le (0 : ℂ) h1)
                ht.le).trans (weightedGrid_ennreal_rpow_le_one_add_rpow _ ht hto)
          _ = 1 + ∫⁻ ω, ENNReal.rpow .. ∂P := by
              simp).trans (add_le_add le_rfl (Finset.single_le_sum
     (f := fun n : ℤ => weightedGrid_term ..)
     (fun _ _ => zero_le) (by
        obtain ⟨hαl, hαu⟩ := abs_le.mp hα
        have hu  := div_le_div_of_nonneg_right hαu hh.le
        have hl : -(A / (g * γ / 8)) ≤ α / (g * γ / 8) := by
          rw [← neg_div]
          gcongr
        have h1 : _ ≤ (⌈α / (g * γ / 8)⌉ : ℝ) := Int.le_ceil _
        have h2 : (⌈_⌉ : ℝ) < α / (g * γ / 8) + 1 := Int.ceil_lt_add_one _
        rw [Finset.mem_Icc]
        constructor
        · have : -n₀ ≤ (⌈α / (g * γ / 8)⌉ : ℝ) := by linarith
          exact_mod_cast this
        · have :  ⌈α / (g * γ / 8)⌉  ≤ (n₀ : ℝ) := by linarith
          exact_mod_cast this)))

/-- The finite-chart softened Coulomb weight at cutoff `r`. -/
def coulombCutoffFiniteWeight {N : ℕ} (γ : ℝ) (α : Fin N → ℝ) (z : Fin N → ℂ)
    (αinf r : ℝ) (x : ℂ) : ℝ≥0∞ :=
  (∏ k, ENNReal.rpow (ENNReal.ofReal (normPlus x / (‖x - z k‖ + Real.exp (-r)))) (γ * α k)) *
    ENNReal.rpow (ENNReal.ofReal (normPlus x)) (γ * αinf)

/-- The inverted-chart softened Coulomb weight at cutoff `r`. -/
def coulombCutoffInfinityWeight {N : ℕ} (γ : ℝ) (α : Fin N → ℝ) (z : Fin N → ℂ)
    (αinf r : ℝ) (u : ℂ) : ℝ≥0∞ :=
  (∏ k, ENNReal.rpow (ENNReal.ofReal (normPlus u / (‖1 - z k * u‖ + Real.exp (-r))))
      (γ * α k)) *
    ENNReal.rpow (ENNReal.ofReal (normPlus u / (‖u‖ + Real.exp (-r)))) (γ * αinf)

/-- The single-chart regularized Coulomb weight. -/
def coulombCutoffWeight (partition : GMCChartPartition) {N : ℕ} (γ : ℝ)
    (α : Fin N → ℝ) (z : Fin N → ℂ) (αinf r : ℝ) (x : ℂ) : ℝ≥0∞ :=
  (partition.finiteWeight x : ℝ≥0∞) * coulombCutoffFiniteWeight γ α z αinf r x +
    (partition.infinityWeight x⁻¹ : ℝ≥0∞) * coulombCutoffInfinityWeight γ α z αinf r x⁻¹

theorem measurable_coulombCutoffFiniteWeight (αinf r : ℝ) : Measurable (coulombCutoffFiniteWeight γ α z αinf r) := by
  unfold coulombCutoffFiniteWeight
  simp
  exact Measurable.mul (Finset.measurable_prod _ fun k _ =>  (ENNReal.measurable_ofReal.comp (measurable_normPlus.div
                                                          (by fun_prop))).pow_const _ ) ((ENNReal.measurable_ofReal.comp measurable_normPlus).pow_const _)

theorem measurable_coulombCutoffInfinityWeight (αinf r : ℝ) : Measurable (coulombCutoffInfinityWeight γ α z αinf r) := by
  unfold coulombCutoffInfinityWeight
  simp
  exact Measurable.mul (Finset.measurable_prod _ fun k _ =>  (ENNReal.measurable_ofReal.comp (measurable_normPlus.div
                                                          (by fun_prop))).pow_const _ ) ((ENNReal.measurable_ofReal.comp (measurable_normPlus.div
                                                              (measurable_norm.add_const _))).pow_const _)

theorem measurable_coulombCutoffWeight (αinf r : ℝ) :
    Measurable (coulombCutoffWeight partition γ α z αinf r) := Measurable.add ((partition.finiteWeight.continuous.measurable.coe_nnreal_ennreal).mul
                                                                            (measurable_coulombCutoffFiniteWeight γ α z αinf r)) (((partition.infinityWeight.continuous.measurable.comp measurable_inv).coe_nnreal_ennreal).mul
                                                                               ((measurable_coulombCutoffInfinityWeight γ α z αinf r).comp measurable_inv))

include hX

/-- The regularized Coulomb mass integrates the single-chart weight against the circle-average
cutoff chaos. -/
theorem regularizedCoulombMass_eq_lintegral {Xc : Ω → ℂ → ℝ → ℝ} (hXc : IsCircleAverage P X Xc) (αinf r : ℝ) (ω : Ω) :
    regularizedCoulombMass P Xc γ partition α z αinf r ω =
      ∫⁻ x, coulombCutoffWeight partition γ α z αinf r x ∂regularizedGMC P Xc γ r ω := by
  let _ := hX.1
  have hfin : Measurable fun x : ℂ => _ *
      coulombCutoffFiniteWeight γ α z αinf r x :=
    (partition.finiteWeight.continuous.measurable.coe_nnreal_ennreal).mul
      (measurable_coulombCutoffFiniteWeight ..)
  have hinf : Measurable fun u : ℂ => _ *
      coulombCutoffInfinityWeight γ α z αinf r u :=
    (partition.infinityWeight.continuous.measurable.coe_nnreal_ennreal).mul
      (measurable_coulombCutoffInfinityWeight ..)
  unfold regularizedCoulombMass
  rw [← regularizedGMC_map_complexInv (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
                                                    ((((hXc.1 r).comp (measurable_const.prodMk measurable_id)).const_mul γ).sub ((((hXc.1 r).comp measurable_swap).pow_const 2).stronglyMeasurable.integral_prod_right.measurable.const_mul _)))), show  ∫⁻ x,  partition.finiteWeight x  *
      (∏ k, ENNReal.rpow ..) *
        ENNReal.rpow .. ∂regularizedGMC ..  =
      ∫⁻ x,  partition.finiteWeight x  * coulombCutoffFiniteWeight γ α z αinf r x
        ∂regularizedGMC P Xc γ r ω by
      simp [coulombCutoffFiniteWeight, mul_assoc], show  ∫⁻ u,  partition.infinityWeight u  *
      (∏ k, ENNReal.rpow ..) * ENNReal.rpow .. ∂(regularizedGMC ..).map _  =
      ∫⁻ x,  partition.infinityWeight _  * coulombCutoffInfinityWeight ..
        ∂regularizedGMC .. by
      rw [lintegral_map _ measurable_inv]
      · apply lintegral_congr
        intro x
        rw [coulombCutoffInfinityWeight, mul_assoc]
      · convert hinf using 1
        simp [coulombCutoffInfinityWeight, mul_assoc], ← lintegral_add_left hfin]
  rfl

end DOZZ.Proofs
