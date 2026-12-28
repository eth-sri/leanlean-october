module

public import DOZZ.FourPoint.RetainedAnnuliGeometry
public import DOZZ.Statements.FourPoint.GammaHalfMoment
public import DOZZ.FourPoint.TaylorKernelMass
public import DOZZ.GMC.SharpMoments.SeibergWeight
public import DOZZ.Statements.Hypergeom.PlanarDifferenceKernel
public import DOZZ.GMC.SharpMoments.ExteriorScale
public import DOZZ.FourPoint.RetainedAnnuliJoint
public import DOZZ.GMC.SharpMoments.LimitWeightedFatou
public import Mathlib.Analysis.Normed.Group.Bounded
public import DOZZ.Hypergeom.Planar.RadialCriteria
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import DOZZ.FourPoint.Reflected.SpatialBoundary
public import DOZZ.GMC.SharpMoments.WeightedLocalRange
public import DOZZ.GMC.SharpMoments.WeightedScale
public import DOZZ.FourPoint.Reflected.IndependentRegroup
public import DOZZ.GMC.SharpMoments.SeibergMoment
public import DOZZ.FourPoint.TaylorExterior
public import DOZZ.FourPoint.TwoRootedDomination
public import DOZZ.GMC.SharpMoments.SeibergPieces
public import DOZZ.GMC.SharpMoments.WeightedLocalSufficiency
public import DOZZ.Statements.Complex.ComplexPolydisc
public import DOZZ.Statements.Complex.RealUpperTail
public import DOZZ.FourPoint.Reflected.FreezingInput
public import DOZZ.FourPoint.Reflected.SourceLateralWitness
public import DOZZ.FourPoint.TaylorTimeIntegration
public import DOZZ.Statements.FourPoint.DualCrossingL

public section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric TopologicalSpace
open scoped ENNReal NNReal

namespace DOZZ.Proofs

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {γ α : ℝ} {X : Ω → Distr} (α₁ : ℝ)
  {M : Ω → Measure ℂ} (hγ : 0 < γ) {r : ℝ} (α₂ : ℝ) (hγ2 : γ < 2) (hX : IsEquatorGFF P X) {q : ℝ}
  (α₃ : ℝ) {p : ℝ} (hγsq : 2 < γ ^ 2) {s : ℝ} (hM : IsGMCOf P X γ M) (hr : 0 < r) (hα : γ / 2 < α)
  (hs : 0 < s) (hp : 0 ≤ p) (hs2 : s ≤ 2) (hα2 : α < 2 / γ) (hq : 1 < q)

include hr in
/-- Two-sided distance comparison controls a power of either sign by a uniform factor. -/
theorem rpow_distance_comparison {x m : ℝ} (L : ℝ) (hm : 1 ≤ m) (hl : r / m ≤ x) (hu : x ≤ m * r) (hpl : -L ≤ p) (hpu : p ≤ L) : x ^ p ≤ m ^ L * r ^ p := by
  have hmpos  := zero_lt_one.trans_le hm
  by_cases hp : 0 ≤ p
  · exact ((Real.rpow_le_rpow ((div_pos hr hmpos).trans_le hl).le hu hp).trans_eq (Real.mul_rpow hmpos.le hr.le)).trans (mul_le_mul_of_nonneg_right
(Real.rpow_le_rpow_of_exponent_le hm hpu) (by positivity))
  · calc
      _ ≤ m ^ (-p) * r ^ p := (Real.rpow_le_rpow_of_nonpos (by positivity) hl (le_of_not_ge hp)).trans_eq (by grind [Real.div_rpow, Real.rpow_neg])
      _ ≤ m ^ L * r ^ p := mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_exponent_le hm (by linarith))
        (by positivity)

/-- On the small origin disk, the negative degenerate charge supplies its exact radius power. -/
theorem gammaHalf_local_kernel_bound {z x : ℂ} {ρ : ℝ} (hρ : 0 < ρ) (hρ2 : ρ ≤ 1 / 2) (hz : ‖z‖ ≤ ρ) (hx : ‖x‖ ≤ ρ) (hx0 : x ≠ 0) :
    ENNReal.ofReal (gammaHalfKernel γ α₁ α₂ α₃ z x) ≤
      ENNReal.ofReal (2 ^ |γ * α₂| * (2 * ρ) ^ (γ ^ 2 / 2)) *
         ENNReal.ofReal ‖x‖  ^ (-γ * α₁) := by
  have hn : normPlus x = 1 := max_eq_left (by linarith)
  have hxpos  := norm_pos_iff.mpr hx0
  have hlow : 1 / 2 ≤ ‖x - 1‖ := by
    have hh := norm_sub_norm_le (1 : ℂ) x
    grind [norm_one, norm_sub_rev]
  have hhigh : ‖x - 1‖ ≤ 2 := by
    grind [norm_sub_le, norm_one]
  have hdistpos : 0 < ‖_‖ := lt_of_lt_of_le (by norm_num) hlow
  have hxz : ‖x - z‖ ≤ 2 * ρ := by
    grind [norm_sub_le]
  have heq : gammaHalfKernel γ α₁ α₂ α₃ z x =
      ‖x - z‖ ^ (γ ^ 2 / 2) * ‖x‖ ^ (-γ * α₁) * ‖x - 1‖ ^ (-γ * α₂) := by
    unfold gammaHalfKernel
    rw [hn, Real.one_rpow, mul_one, neg_mul γ α₁, neg_mul γ α₂,
      Real.rpow_neg hxpos.le, Real.rpow_neg hdistpos.le]
    field_simp
  have hp := Real.rpow_le_rpow (norm_nonneg _) hxz (by positivity : 0 ≤ γ ^ 2 / 2)
  have htail : ‖x - 1‖ ^ (-γ * α₂) ≤ (2 : ℝ) ^ |γ * α₂| := by
    have hh := coulombWeight_rpow_le   (by norm_num)
      (by linarith) hhigh (-γ * α₂)
    grind
  have hW : 0 ≤ ‖x‖ ^ (-γ * α₁) := Real.rpow_nonneg (norm_nonneg _) _
  have hscale : 0 ≤ (2 : ℝ) ^ |γ * α₂| * (2 * ρ) ^ (γ ^ 2 / 2) := by positivity
  rw [ENNReal.ofReal_rpow_of_pos hxpos, ← ENNReal.ofReal_mul hscale, heq]
  apply ENNReal.ofReal_le_ofReal
  have h := mul_le_mul_of_nonneg_right hp hW
  have hh := mul_le_mul h htail (Real.rpow_nonneg (norm_nonneg _) _) (by positivity)
  linarith

include hγ

include hγsq hα hα2 in
/-- The time exponent retains alpha_1; it lies strictly between -1 and 0 (erratum K20, see
docs/ERRATA-AND-DEVIATIONS.md). -/
theorem twoRooted_time_exponent :
    γ * (Q γ - α) - 2 = γ ^ 2 / 2 - γ * α ∧
      1 < γ * (Q γ - α) ∧ γ * (Q γ - α) < 2 := by
  have he : γ * (Q γ - α) = 2 + γ ^ 2 / 2 - γ * α := by
    unfold Q
    field_simp
  have hm1 : γ * α < 2 := by simpa only [mul_comm] using (lt_div_iff₀ hγ).mp hα2
  have hm2 := mul_lt_mul_of_pos_left hα hγ
  grind

/-- On the origin annulus with the moving root separated by half its inner radius,
the precise squared-denominator kernel is bounded by the power κ-4. -/
theorem gammaHalf_annular_kernel_bound {z x : ℂ} (hx : ‖x‖ ≤ 1 / 2) (hxpos : 0 < ‖x‖) (hz : ‖z‖ ≤ ‖x‖ / 2) :
    ENNReal.ofReal (gammaHalfKernel γ α₁ α₂ α₃ z x / ‖x - z‖ ^ 2) ≤
      ENNReal.ofReal (2 ^ (|γ * α₂| + |γ ^ 2 / 2 - 2|)) *
        ENNReal.ofReal (‖x‖ ^ (γ * (Q γ - α₁) - 4)) := by
  have hn : normPlus x = 1 := max_eq_left (by linarith)
  have hlow : ‖x‖ / 2 ≤ ‖x - z‖ := by
    grind [norm_sub_norm_le]
  have hlow1 : 1 / 2 ≤ ‖x - 1‖ := by
    have hh := norm_sub_norm_le (1 : ℂ) x
    grind [norm_one, norm_sub_rev]
  have heq : gammaHalfKernel γ α₁ α₂ α₃ z x / ‖x - z‖ ^ 2 =
      ‖x - z‖ ^ (γ ^ 2 / 2 - 2) * ‖x‖ ^ (-γ * α₁) * ‖x - 1‖ ^ (-γ * α₂) := by
    unfold gammaHalfKernel
    rw [hn, Real.one_rpow, mul_one, Real.rpow_sub (by linarith), Real.rpow_two,
      neg_mul γ α₁, neg_mul γ α₂, Real.rpow_neg hxpos.le, Real.rpow_neg (by positivity)]
    field_simp
  have htail : ‖x - 1‖ ^ (-γ * α₂) ≤ (2 : ℝ) ^ |γ * α₂| := by
    simpa only [neg_mul, abs_neg] using coulombWeight_rpow_le  
      (by norm_num) (by linarith) (by
        grind [norm_sub_le, norm_one]) (-γ * α₂)
  have hprod := mul_le_mul
    (mul_le_mul_of_nonneg_right (rpow_distance_comparison hxpos |γ ^ 2 / 2 - 2| (by norm_num) hlow (by
                       grind [norm_sub_le]) (neg_abs_le _) (le_abs_self _)) (Real.rpow_nonneg (norm_nonneg x) (-γ * α₁))) htail
    (Real.rpow_nonneg (norm_nonneg _) _) (by positivity)
  have hexp : γ ^ 2 / 2 - 2 + -γ * α₁ = γ * (Q γ - α₁) - 4 := by
    unfold Q
    grind
  rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ (2 : ℝ) ^ (|γ * α₂| + |γ ^ 2 / 2 - 2|)), heq]
  apply ENNReal.ofReal_le_ofReal
  exact hprod.trans_eq (by
          grind [Real.rpow_add])

omit hγ

/-- A finite constant before every positive radius, with the literal tail exponent a+2. -/
theorem planar_radial_tail_bound (a : ℝ) (ha : a < -2) :
    ∃ C , 0 < C ∧ ∀ ρ , 0 < ρ →
       ∫⁻ x : ℂ in (Metric.ball 0 ρ)ᶜ, ENNReal.ofReal (‖x‖ ^ a)  ≤ ENNReal.ofReal (C * ρ ^ (a + 2)) := by
  let J  := ∫⁻ x : ℂ in (Metric.ball 0 1)ᶜ, ENNReal.ofReal (‖x‖ ^ a)
  have hJ : J < ⊤ := by
    simpa only [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)] using
      (hasFiniteIntegral_iff_norm _).mp ((integrableOn_norm_rpow_ball_compl_iff a 1 zero_lt_one).mpr ha).hasFiniteIntegral
  refine ⟨J.toReal + 1, by positivity, ?_⟩
  intro ρ hρ
  rw [show (∫⁻ x : ℂ in (Metric.ball 0 ρ)ᶜ, ENNReal.ofReal _) = ENNReal.ofReal _ * ∫⁻ x : ℂ in (Metric.ball 0 1)ᶜ, ENNReal.ofReal _ by
      let F : ℂ → ℝ≥0∞ := ((Metric.ball 0 ρ)ᶜ).indicator (fun x => ENNReal.ofReal (‖x‖ ^ a))
      have hf : Measurable F := (ENNReal.measurable_ofReal.comp (measurable_norm.pow_const a)).indicator measurableSet_ball.compl
      have hcomp : (fun x  => F (ρ • x)) =
          fun x : ℂ => ENNReal.ofReal (ρ ^ a) * ((Metric.ball 0 1)ᶜ).indicator (fun y => ENNReal.ofReal (‖y‖ ^ a)) x := by
        funext x
        have hn : ‖ρ • x‖ = ρ * ‖x‖ := by simp [abs_of_pos hρ]
        have hm : ρ • x ∈ (Metric.ball (0 : ℂ) ρ)ᶜ ↔ x ∈ (Metric.ball (0 : ℂ) 1)ᶜ := by
          simp only [mem_compl_iff, Metric.mem_ball, dist_zero_right, hn]
          simp_all
        grind [Set.indicator_of_mem, Real.mul_rpow, ENNReal.ofReal_mul, Real.rpow_nonneg, Set.indicator_of_notMem]
      have hmap := Measure.map_addHaar_smul (volume : Measure ℂ) hρ.ne'
      have hchange := lintegral_map (μ := (volume : Measure ℂ)) hf (measurable_const_smul ρ)
      rw [hmap, lintegral_smul_measure, Complex.finrank_real_complex, abs_of_pos (by positivity)] at hchange
      change ENNReal.ofReal _ * (∫⁻ x, _) = _ at hchange
      rw [hcomp, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        lintegral_indicator measurableSet_ball.compl] at hchange
      calc
        _ = ENNReal.ofReal _ * (ENNReal.ofReal _ * ∫⁻ x, F x) := by rw [← mul_assoc, show ENNReal.ofReal (ρ ^ 2) * ENNReal.ofReal ((ρ ^ 2)⁻¹) = 1 by simp [← ENNReal.ofReal_mul (sq_nonneg ρ), mul_inv_cancel₀ (pow_ne_zero _ hρ.ne')], one_mul, lintegral_indicator measurableSet_ball.compl]
        _ = ENNReal.ofReal (ρ ^ 2) * (ENNReal.ofReal (ρ ^ a) * ∫⁻ x in (Metric.ball (0 : ℂ) 1)ᶜ, ENNReal.ofReal (‖x‖ ^ a)) := by
          simp [F, lintegral_indicator measurableSet_ball.compl, hchange]
        _ = _ := by rw [← mul_assoc, show ENNReal.ofReal (ρ ^ 2) * ENNReal.ofReal (ρ ^ a) = ENNReal.ofReal (ρ ^ (a + 2)) by
                        rw [← ENNReal.ofReal_mul (sq_nonneg ρ), ← Real.rpow_natCast, ← Real.rpow_add hρ]
                        ring_nf]]
  have hj : J ≤ ENNReal.ofReal (J.toReal + 1) := (ENNReal.ofReal_toReal hJ.ne).symm.trans_le (ENNReal.ofReal_le_ofReal (by linarith))
  exact (mul_le_mul' le_rfl hj).trans_eq (by grind [ENNReal.ofReal_mul, Real.rpow_nonneg, mul_comm])

include hs hp hs2 in
/-- Bound the absolute numerator, reduce the local square order, and insert the weighted mass.
All four masses may be zero or infinite; only the deterministic weights are finite positive. -/
theorem intermediate_scalar_bound {A L I W : ℝ≥0∞} {d w : ℝ} (hd : 0 < d) (hw : 0 < w) (hA : A ≤ ENNReal.ofReal d⁻¹ * L) (hL : L ≤ I) (hW : L ≤ ENNReal.ofReal w * W) :
    A ^ 2 * I ^ (-p - 2) ≤ ENNReal.ofReal ( d⁻¹  ^ 2 * w ^ s) * (W ^ s * I ^ (-p - s)) := by
  calc
    A ^ 2 * I ^ (-p - 2) ≤  ENNReal.ofReal d⁻¹  ^ 2 * (L ^ 2 * I ^ (-p - 2)) := (mul_le_mul' (pow_le_pow_left' hA 2) le_rfl).trans_eq (by ring)
    _ ≤  ENNReal.ofReal d⁻¹  ^ 2 * (L ^ s * I ^ (-p - s)) :=
      mul_le_mul' le_rfl (by
      by_cases hA0 : L = 0
      · simp_all
      by_cases hI0 : I = 0
      · simp_all
      by_cases hItop : I = ⊤
      · have hneg2 : -p - 2 < 0 := by linarith
        simp_all
      have hcombine : I ^ (2 - s) * I ^ (-p - 2) = I ^ (-p - s) := by
        simp [← ENNReal.rpow_add _ _ hI0 hItop]
      rw [show L ^ 2 = L ^ s * L ^ (2 - s) by
          rw [← ENNReal.rpow_two, ← ENNReal.rpow_add s _ hA0 (ne_top_of_le_ne_top hItop hL)]
          simp, mul_assoc]
      exact (mul_le_mul' le_rfl (mul_le_mul' (ENNReal.rpow_le_rpow hL (sub_nonneg.mpr hs2)) le_rfl)).trans_eq (by grind))
    _ ≤ _ := (mul_le_mul' le_rfl (mul_le_mul' (ENNReal.rpow_le_rpow hW hs.le) le_rfl)).trans_eq (by
          rw [ENNReal.mul_rpow_of_nonneg _ _ hs.le, ENNReal.ofReal_rpow_of_pos hw,
            ← ENNReal.ofReal_pow (inv_nonneg.mpr hd.le), ENNReal.ofReal_mul (sq_nonneg _)]
          ac_rfl)

include hγ hγ2

include hs hp hs2 hX hM hq in
/-- The supplied-GMC intermediate square has its full Holder/radius exponent. The constant
precedes z, rho and the deleted near-root radius d. -/
theorem twoRooted_intermediate_physical_bound (hα₁ : α₁ < Q γ) (hrange : q * s < min (4 / γ ^ 2) (2 / γ * (Q γ - α₁))) :
    ∃ C , 0 < C ∧ ∀ ρ , 0 < ρ → ρ ≤ 1 / 4 →
      ∀ z , ‖z‖ ≤ ρ → ∀ d , 0 < d →
        gammaHalfTwoRootedMajorantOn P M γ α₁ α₂ α₃ p z
          (Metric.ball 0 ρ \ Metric.ball z d) ≤ ENNReal.ofReal
            (C *  d⁻¹  ^ 2 * ρ ^ ( γ ^ 2 / 2  * s +
              (γ * (Q γ - α₁) * (q * s) - γ ^ 2 * (q * s) ^ 2 / 2) / q)) := by
  obtain ⟨Cmix, hCmix, hmixed⟩ :=  show ∃ C , 0 < C ∧ ∀ z : ℂ, ‖z‖ ≤ 1 / 4 → ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 / 2 →  ∫⁻ ω,  weightedGmcBallMass γ (M ω) α₁ 0 ρ  ^ s *  coulombMass γ (M ω) ![-γ / 2, α₁, α₂] ![z, 0, 1] α₃  ^ (-p - s) ∂P  ≤ ENNReal.ofReal (C * ρ ^ ((γ * (Q γ - α₁) * (q * s) - γ ^ 2 * (q * s) ^ 2 / 2) / q)) by
      have hHolder  := Real.HolderConjugate.conjExponent hq
      have hq'  := hHolder.symm.pos
      obtain ⟨CA, hCA, hA⟩ :=  show ∃ C , 0 < C ∧ ∀ r : ℝ, 0 < r → r ≤ 1 / 2 → weightedGmcBallMoment P M γ α₁ 0 r _ ≤ ENNReal.ofReal (C * r ^ (γ * (Q γ - α₁) * (q * s) - γ ^ 2 * (q * s) ^ 2 / 2)) by
          let m  := weightedGmcBallMoment P M γ α₁ 0 (1 / 2) (q * s)
          let E  := γ * (Q γ - α₁) * (q * s) - γ ^ 2 * (q * s) ^ 2 / 2
          refine ⟨(2 : ℝ) ^ E * (m.toReal + 1), by positivity, ?_⟩
          intro r hr hr2
          have hscale := gmc_weighted_ball_moment_scale (P := P) (X := X) (M := M) (p := q * s) (c := 2 * r) (R := 1 / 2) γ hX (by positivity) α₁ hM (by linarith) (by norm_num) (by norm_num)
          rw [show  2 * r  * (1 / 2) = r by ring, show (2 - γ * α₁) * (q * s) + γ ^ 2 * (q * s) / 2 - γ ^ 2 * (q * s) ^ 2 / 2 = E by
              grind [Q]] at hscale
          rw [hscale]
          exact (mul_le_mul' le_rfl ((ENNReal.ofReal_toReal ((equatorGFF_GMC_weighted_local_moment_range (P := P) (X := X) (γ := γ) (M := M) (α := α₁) (p := q * s) hX hγ hγ2 hM hα₁ (mul_pos (zero_lt_one.trans hq) hs) 0 _ (by norm_num)).mpr hrange).ne).symm.trans_le (ENNReal.ofReal_le_ofReal (by linarith)) : m ≤ ENNReal.ofReal (m.toReal + 1))).trans_eq (by
                  rw [← ENNReal.ofReal_mul ((Real.rpow_pos_of_pos (by positivity) _).le : 0 ≤ (2 * r) ^ E), Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hr.le]
                  grind) 
      obtain ⟨CB, hCB, hB⟩ := coulomb_inverse_moment_uniform_roots (P := P) (X := X) (M := M) (q := q.conjExponent * (p + s)) γ α₃ hX hγ hγ2 hM _ (mul_nonneg hq'.le (by positivity))
      let C  := CA ^ (1 / q) * CB ^ (1 / q.conjExponent)
      have hC : 0 < C := by positivity
      refine ⟨C, hC, ?_⟩
      intro z hz ρ hρ hρ2
      have hy i : ‖(![z, 0, 1] : Fin 3 → ℂ) i‖ ≤ 1 := by
        fin_cases i
        · change ‖z‖ ≤ 1
          linarith
        · norm_num
        norm_num
      have hW := gmc_weighted_mass_aemeasurable (P := P) (X := X) (γ := γ) (M := M) hX hγ hγ2 hM α₁ 0 ρ
      have hI := gmc_coulombMass_aemeasurable (P := P) (X := X) (γ := γ) (M := M) hX hγ hγ2 hM ![z, 0, 1] ![-γ / 2, α₁, α₂] α₃
      have h := ENNReal.lintegral_mul_le_Lp_mul_Lq P hHolder (hW.pow_const s) (hI.pow_const (-p - s))
      have heB : (-p - s) * q.conjExponent = -(q.conjExponent * (p + s)) := by ring
      simp only [← ENNReal.rpow_mul, mul_comm s q, heB] at h
      have h1 := ENNReal.rpow_le_rpow (hA ρ hρ hρ2) (by positivity : 0 ≤ 1 / q)
      have hscale : 0 < CA * ρ ^ (γ * (Q γ - α₁) * (q * s) - γ ^ 2 * (q * s) ^ 2 / 2) := mul_pos hCA (Real.rpow_pos_of_pos hρ _)
      exact (h.trans (mul_le_mul' h1 (ENNReal.rpow_le_rpow (hB _ hy) (by positivity : 0 ≤ 1 / q.conjExponent)))).trans_eq (by
              rw [ENNReal.ofReal_rpow_of_pos hscale, ENNReal.ofReal_rpow_of_pos hCB,
                ← ENNReal.ofReal_mul (Real.rpow_pos_of_pos hscale _).le,
                Real.mul_rpow hCA.le (Real.rpow_nonneg hρ.le _), ← Real.rpow_mul hρ.le]
              grind) 
  let T  := (2 : ℝ) ^ (|γ * α₂| * s +  γ ^ 2 / 2  * s)
  refine ⟨T * Cmix, by positivity, ?_⟩
  intro ρ hρ hρ4 z hz d hd
  have hρ2 : ρ ≤ 1 / 2 := hρ4.trans (by norm_num)
  exact (((lintegral_mono_ae (by
filter_upwards [gammaHalfMass_eq_coulombMass_ae    γ α₁ α₂ α₃ z hX hγ hγ2 hM,
 gmc_singleton_mass_eq_zero_ae P X hX γ hγ hγ2 M hM 0] with ω hmass h0
exact intermediate_scalar_bound      hs hp hs2 hd (by positivity) (LE.le.trans_eq (by
apply setLIntegral_mono' (measurableSet_ball.diff measurableSet_ball)
intro x hx
rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hd.le)]
apply ENNReal.ofReal_le_ofReal
have hh := div_le_div_of_nonneg_left (gammaHalfKernel_nonneg γ α₁ α₂ α₃ z x) hd (by simpa only [Metric.mem_ball, dist_eq_norm, not_lt] using hx.2)
grind) (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top)) (by
   grind [setLIntegral_le_lintegral]) ((lintegral_mono_set Set.sdiff_subset).trans
                                                                                     (show  ∫⁻ x in Metric.ball 0 ρ, ENNReal.ofReal (gammaHalfKernel γ α₁ α₂ α₃ z x) ∂ M ω   ≤ ENNReal.ofReal ((2 : ℝ) ^ |γ * α₂| * (2 * ρ) ^ (γ ^ 2 / 2)) * weightedGmcBallMass γ _ α₁ 0 ρ by
    have hx0 : ∀ᵐ x ∂ M ω , x ≠ 0 := by apply ae_iff.mpr; simpa using h0
    unfold weightedGmcBallMass
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_of_ae hx0, ae_restrict_mem measurableSet_ball] with x hnonzero hx
    simpa using gammaHalf_local_kernel_bound     α₁ α₂ α₃ hρ hρ2 hz (by
                  have hh : ‖x‖ < ρ := by simp_all
                  linarith) hnonzero)))).trans_eq
(lintegral_const_mul' _ _ ENNReal.ofReal_ne_top)).trans (mul_le_mul' le_rfl (hmixed z (hz.trans hρ4) ρ hρ hρ2))).trans_eq (by
          rw [← ENNReal.ofReal_mul (by positivity), show ((2 : ℝ) ^ |γ * α₂| * (2 * ρ) ^ (γ ^ 2 / 2)) ^ s = T * ρ ^ ( γ ^ 2 / 2  * s) by
              grind [Real.mul_rpow, Real.rpow_nonneg, Real.rpow_mul, Real.rpow_add]]
          congr 1
          rw [Real.rpow_add hρ]
          ring)

include hγsq hα hα2 hq in
/-- The optimized intermediate-region order lies strictly below both GMC thresholds.
The reduced order is below 2, so the interpolation of the square in the proof of
[KRV, (fundest)] is legitimate. -/
theorem twoRooted_optimized_order :
    let r := (γ / 2 + Q γ - α) / (γ * q)
    0 < r ∧ r < 2 ∧
      q * r < min (4 / γ ^ 2) (2 / γ * (Q γ - α)) ∧
        γ * (Q γ - α + γ / 2) * r - γ ^ 2 * q * r ^ 2 / 2 =
          (γ / 2 + Q γ - α) ^ 2 / (2 * q) := by
  have hqpos  := zero_lt_one.trans hq
  have hγsqpos  := sq_pos_of_pos hγ
  have hQmult : γ * Q γ = 2 + γ ^ 2 / 2 := by unfold Q; field_simp
  have hαupper : γ * α < 2 := by simpa only [mul_comm] using (lt_div_iff₀ hγ).mp hα2
  have ha : 0 < γ / 2 + Q γ - α := by nlinarith
  have hrpos  := div_pos ha (mul_pos hγ hqpos)
  have horder : q * ((γ / 2 + Q γ - α) / (γ * q)) = (γ / 2 + Q γ - α) / γ := by
    field_simp
  have hbulk : (γ / 2 + Q γ - α) / γ < 4 / γ ^ 2 := by
    apply (div_lt_div_iff₀ hγ hγsqpos).mpr
    nlinarith
  have hinsertion : (γ / 2 + Q γ - α) / γ < 2 / γ * (Q γ - α) := by
    rw [div_mul_eq_mul_div]
    apply (div_lt_div_iff_of_pos_right hγ).mpr
    unfold Q
    linarith
  have hsmall : (γ / 2 + Q γ - α) / γ < 2 := by
    apply (div_lt_iff₀ hγ).mpr
    nlinarith
  refine ⟨hrpos, ?_, ?_, ?_⟩
  · nlinarith
  · grind
  · field_simp
    ring

include hp hX hM in
/-- A uniform near-root bound for the actual supplied GMC. The same fixed disk controls the
inserted inverse moment; the planar radial exponent exceeds -2 for every positive gamma. -/
theorem twoRooted_near_bound :
    ∃ C , 0 < C ∧ ∀ z , z ≠ 0 → ‖z‖ ≤ 1 / 4 →
      ∀ d , 0 < d → d ≤ ‖z‖ / 2 →
        gammaHalfTwoRootedMajorantOn P M γ α₁ α₂ α₃ p z (Metric.ball z d) ≤
          ENNReal.ofReal (C * ‖z‖ ^ (-γ * α₁) * d ^ (γ ^ 2 / 2)) := by
  obtain ⟨C₀, hC₀, hsp⟩ := twoRooted_annular_spatial_bound hX hγ hγ2 hM α₁ α₂ α₃ hp
  obtain ⟨C₁, hC₁, hball⟩ := planar_radial_ball_bound (a := γ ^ 2 / 2 - 2) (by nlinarith only [sq_pos_of_pos hγ])
  let k  := (2 : ℝ) ^ (|γ * α₁| + |γ * α₂|)
  refine ⟨C₀ * k * C₁, by positivity, ?_⟩
  intro z hz hz4 d hd hdsmall
  have hnear (x : ℂ) (hx : x ∈ Metric.ball z d)  :=
    (show ‖x - z‖ < d by grind [Metric.mem_ball, dist_eq_norm]).le.trans hdsmall
  have hunit (x : ℂ) (hx : x ∈ Metric.ball z d) : ‖x‖ ≤ 1 / 2 := by
    grind [norm_sub_norm_le]
  have hkernel :  ∫⁻ x in Metric.ball z d, _  ≤
      ENNReal.ofReal (k * _) * ENNReal.ofReal (C₁ * d ^ (γ ^ 2 / 2)) := (setLIntegral_mono' measurableSet_ball fun x hx =>  show ENNReal.ofReal (gammaHalfKernel γ α₁ α₂ α₃ z x / ‖x - z‖ ^ 2) ≤ ENNReal.ofReal ((2 : ℝ) ^ (|γ * α₁| + |γ * α₂|) * ‖z‖ ^ (-γ * α₁)) * ENNReal.ofReal (‖x - z‖ ^ (γ ^ 2 / 2 - 2)) by
      have hzpos  := norm_pos_iff.mpr hz
      have hxlow : ‖z‖ / 2 ≤ ‖x‖ := by
        grind [norm_sub_norm_le, norm_sub_rev]
      have hxhigh : ‖x‖ ≤ 2 * ‖z‖ := by
        grind [norm_sub_norm_le]
      have hn : normPlus x = 1 := max_eq_left (by linarith)
      have hlow1 : 1 / 2 ≤ ‖x - 1‖ := by
        have hh := norm_sub_norm_le (1 : ℂ) x
        grind [norm_one, norm_sub_rev]
      by_cases hxz : x = z
      · bound
      have heq : gammaHalfKernel γ α₁ α₂ α₃ z x / ‖x - z‖ ^ 2 =
          ‖x - z‖ ^ (γ ^ 2 / 2 - 2) * ‖x‖ ^ (-γ * α₁) * ‖x - 1‖ ^ (-γ * α₂) := by
        unfold gammaHalfKernel
        rw [hn, Real.one_rpow, mul_one, Real.rpow_sub (norm_pos_iff.mpr (sub_ne_zero.mpr hxz)), Real.rpow_two,
          neg_mul γ α₁, neg_mul γ α₂, Real.rpow_neg (by positivity), Real.rpow_neg (by positivity)]
        field_simp
      have htail : ‖x - 1‖ ^ (-γ * α₂) ≤ (2 : ℝ) ^ |γ * α₂| := by
        simpa only [neg_mul, abs_neg] using coulombWeight_rpow_le  
          (by norm_num) (by linarith) (by
            grind [norm_sub_le, norm_one]) (-γ * α₂)
      have hprod := mul_le_mul
        (mul_le_mul_of_nonneg_left (rpow_distance_comparison (p := -γ * α₁) hzpos |γ * α₁| (by norm_num) hxlow hxhigh (by grind) (by grind)) (Real.rpow_nonneg (norm_nonneg (x - z)) (γ ^ 2 / 2 - 2))) htail
        (Real.rpow_nonneg (norm_nonneg _) _) (by positivity)
      rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ (2 : ℝ) ^ (|γ * α₁| + |γ * α₂|) * ‖z‖ ^ (-γ * α₁)), heq]
      apply ENNReal.ofReal_le_ofReal
      exact hprod.trans_eq (by grind [Real.rpow_add]) ).trans ((lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).trans_le (mul_le_mul' le_rfl (by grind)))
  exact ((hsp z hz4 _ measurableSet_ball hunit).trans (mul_le_mul' le_rfl hkernel)).trans_eq (by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hC₀.le]
          grind)

omit hγ2

include hγsq hα hα2 in
/-- Choose all exponents before the spatial scale, on the literal corrected Taylor domain. -/
theorem twoRooted_region_parameters :
    ∃ q δ ε η , 1 < q ∧ 0 < δ ∧ δ < 1 ∧ 0 < ε ∧ 0 < η ∧
      η < 2 - γ * (Q γ - α) ∧ η ≤ δ * (γ * (α - γ / 2)) ∧
        η ≤ (α - 2 / γ) ^ 2 / 2 ∧
          γ * (Q γ - α) - 2 + η ≤
            -2 - 2 * ε + (1 - δ) * (γ / 2 + Q γ - α) ^ 2 / (2 * q) := by
  obtain ⟨_, hκ, hκ2⟩ := twoRooted_time_exponent hγ hγsq hα hα2
  obtain ⟨heq, hgain⟩ :=  show (γ / 2 + Q γ - α) ^ 2 / 2 - γ * (Q γ - α) = (Q γ - α - γ / 2) ^ 2 / 2 ∧ 0 < (Q γ - α - γ / 2) ^ 2 / 2 by
      grind [Q, sq_pos_of_pos] 
  obtain ⟨_, hn⟩ :=  show 2 - 2 * γ * α + (3 * γ / 2 + α - Q γ) ^ 2 / 2 = γ * (Q γ - α) - 2 + (α - 2 / γ) ^ 2 / 2 ∧ 0 < (α - 2 / γ) ^ 2 / 2 by
      grind 
  have hκ :=  zero_lt_one.trans hκ 
  let q  := ( (γ / 2 + Q γ - α) ^ 2  + 2 * (γ * (Q γ - α))) / (4 * (γ * (Q γ - α)))
  have hq : 1 < q := by
    bound
  let E  :=  (γ / 2 + Q γ - α) ^ 2  / (2 * q)
  have hE :  γ * (Q γ - α)  < E := by
    apply (lt_div_iff₀ (by positivity)).mpr
    have heq :  γ * (Q γ - α)  * (2 * q) = ( (γ / 2 + Q γ - α) ^ 2  + 2 * (γ * (Q γ - α))) / 2 := by grind
    linarith
  have hEpos  := hκ.trans hE
  let g  := E -  γ * (Q γ - α) 
  let δ  := min (1 / 2) (g / (4 * E))
  have hδE : δ * E ≤ g / 4 := by
    have hh := mul_le_mul_of_nonneg_right (min_le_right (1 / 2) (g / (4 * E))) hEpos.le
    have heq : g / (4 * E) * E = g / 4 := by field_simp
    linarith
  let ε  := g / 8
  let η  := min (g / 4) (min (δ * (γ * (α - γ / 2)) / 2) (min ( (α - 2 / γ) ^ 2 / 2  / 2) ((2 -  γ * (Q γ - α) ) / 2)))
  have hη : 0 < η := lt_min (by positivity)
    (by positivity)
  have hηd : η ≤ _ := (min_le_right ..).trans (min_le_left ..)
  have hηn : η ≤ _ := ((min_le_right ..).trans (min_le_right ..)).trans (min_le_left ..)
  have hηκ : η ≤ _ :=
    ((min_le_right ..).trans (min_le_right ..)).trans (min_le_right ..)
  refine ⟨q, δ, ε, η, hq, by positivity, (min_le_left ..).trans_lt (by norm_num), by positivity, hη, ?_, ?_, ?_, ?_⟩
  · linarith
  · linarith
  · linarith
  grind

omit hγ

include hr in
/-- Integrate the actual three Taylor contributions against a positive source majorant.
This adapter keeps the analytic square estimate as an explicit input. -/
theorem twoRooted_term_power_bound {C e : ℝ} (hC : 0 ≤ C) (he : -1 < e) (hI : ∀ w , w ≠ 0 → ‖w‖ ≤ r →
      gammaHalfTwoRootedMajorant P M γ α₁ α₂ α₃ p w ≤ ENNReal.ofReal (C * ‖w‖ ^ e)) :
    ∀ z , z ≠ 0 → ‖z‖ ≤ r →
      ‖gammaHalfTwoRootedTerm P M γ α₁ α₂ α₃ p z‖ ≤
         4 * ‖p * (p + 1) * (γ ^ 2 / 4) ^ 2‖ * C / (e + 1)  * ‖z‖ ^ (e + 2) := by
  let F₁ : ℂ → ℂ := fun w => ∫ ω,
    ((coulombMass γ (M ω) ![-γ / 2, α₁, α₂] ![w, 0, 1] α₃ ^ (-p - 2)).toReal : ℂ) *
      gammaHalfRootKernelZ M γ α₁ α₂ α₃ ω w ^ 2 ∂P
  let F₂ : ℂ → ℂ := fun w => ∫ ω,
    ((coulombMass γ (M ω) ![-γ / 2, α₁, α₂] ![w, 0, 1] α₃ ^ (-p - 2)).toReal : ℂ) *
      gammaHalfRootKernelZ M γ α₁ α₂ α₃ ω w * gammaHalfRootKernelBar M γ α₁ α₂ α₃ ω w ∂P
  have hF₁ : ∀ w : ℂ, w ≠ 0 → ‖w‖ ≤ r → ‖F₁ w‖ ≤ C * ‖w‖ ^ e := by
    intro w hw hwr
    apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
    rw [ofReal_norm]
    exact (twoRooted_square_expectation_enorm_le M w P γ α₁ α₂ α₃ p).trans (hI w hw hwr)
  have hF₂ : ∀ w : ℂ, w ≠ 0 → ‖w‖ ≤ r → ‖F₂ w‖ ≤ C * ‖w‖ ^ e := by
    intro w hw hwr
    apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
    rw [ofReal_norm]
    exact (twoRooted_mixed_expectation_enorm_le M w P γ α₁ α₂ α₃ p).trans (hI w hw hwr)
  intro z hz hzr
  have hnz : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have htime₁ := time_integral_bound e he F₁ hC hr hF₁ hz hzr
  have htime₂ := time_integral_bound e he F₂ hC hr hF₂ hz hzr
  let c  := p * (p + 1) * (γ ^ 2 / 4) ^ 2
  have hP₁ : ‖gammaHalfTwoRootedP1 P M γ α₁ α₂ α₃ p z‖ ≤
      ‖c‖ * ‖z‖ ^ 2 * (C * ‖z‖ ^ e / (e + 1)) := by
    change ‖(c : ℂ) * z ^ 2 * (∫ t in Icc (0 : ℝ) 1, (1 - t : ℝ) * F₁ ((t : ℂ) * z))‖ ≤ _
    grind [norm_mul, norm_pow, Complex.norm_real, mul_le_mul_of_nonneg_left, norm_nonneg]
  have hP₂ : ‖gammaHalfTwoRootedP2 P M γ α₁ α₂ α₃ p z‖ ≤
      2 * ‖c‖ * ‖z‖ ^ 2 * (C * ‖z‖ ^ e / (e + 1)) := by
    have hc2 : 2 * p * (p + 1) * (γ ^ 2 / 4) ^ 2 = 2 * c := by dsimp only [c]; ring
    unfold gammaHalfTwoRootedP2
    rw [hc2, norm_mul, norm_mul, norm_mul, norm_star, Complex.norm_real,
      norm_mul, Real.norm_of_nonneg (by positivity)]
    have hcoef : 0 ≤  2 * ‖c‖ * ‖z‖  * ‖z‖ := by positivity
    have h := mul_le_mul_of_nonneg_left htime₂ hcoef
    simpa only [F₂, ENNReal.rpow_eq_pow, pow_two, mul_assoc] using h
  have hP₃ : ‖gammaHalfTwoRootedP3 P M γ α₁ α₂ α₃ p z‖ =
      ‖gammaHalfTwoRootedP1 P M γ α₁ α₂ α₃ p z‖ := norm_star _
  have hsum : ‖gammaHalfTwoRootedTerm P M γ α₁ α₂ α₃ p z‖ ≤
      4 * ‖c‖ * ‖z‖ ^ 2 * (C * ‖z‖ ^ e / (e + 1)) := by
    have hadd := (norm_add_le
      (gammaHalfTwoRootedP1 P M γ α₁ α₂ α₃ p z + gammaHalfTwoRootedP2 P M γ α₁ α₂ α₃ p z)
      (gammaHalfTwoRootedP3 P M γ α₁ α₂ α₃ p z)).trans
        (add_le_add (norm_add_le (gammaHalfTwoRootedP1 P M γ α₁ α₂ α₃ p z)
          (gammaHalfTwoRootedP2 P M γ α₁ α₂ α₃ p z)) le_rfl)
    rw [hP₃] at hadd
    apply hadd.trans <;> grind
  have heq : 4 * ‖c‖ * ‖z‖ ^ 2 * (C * ‖z‖ ^ e / (e + 1)) =
       4 * ‖c‖ * C / (e + 1)  * ‖z‖ ^ (e + 2) := by
    grind [Real.rpow_add, Real.rpow_two]
  exact hsum.trans_eq heq

include hγ hγsq hX hM

theorem gammaHalf_twoRooted_Taylor_is_littleO (hγ₂ : γ < 2) (hα₁ : γ / 2 < α₁) (hα₁₂ : α₁ < 2 / γ) (hα₂ : α₂ < Q γ) (hα₃ : α₃ < Q γ) (hs : 2 * Q γ + γ / 2 < α₁ + α₂ + α₃) :
    IsComplexLittleOAtZero (γ * (Q γ - α₁))
      (gammaHalfTwoRootedTerm P M γ α₁ α₂ α₃
        ((α₁ + α₂ + α₃ - γ / 2 - 2 * Q γ) / γ)) := by
  have _hsource_charges : α₂ < Q γ ∧ α₃ < Q γ := ⟨hα₂, hα₃⟩
  let p : ℝ := (α₁ + α₂ + α₃ - γ / 2 - 2 * Q γ) / γ
  have hp : 0 ≤ p := (div_pos (by linarith) hγ).le
  obtain ⟨η, C, r, hη, hC, hr, hI⟩ :=  show ∃ η C r₀ : ℝ, 0 < η ∧ 0 < C ∧ 0 < r₀ ∧ ∀ z : ℂ, z ≠ 0 → ‖z‖ ≤ r₀ → gammaHalfTwoRootedMajorant P M γ α₁ α₂ α₃ p z ≤ ENNReal.ofReal (C * ‖z‖ ^ (γ * (Q γ - α₁) - 2 + η)) by
      let κ  := γ * (Q γ - α₁)
      let W  := (γ / 2 + Q γ - α₁) ^ 2
      obtain ⟨q, δ, ε, η₀, hq, hδ, hδ1, hε, hη₀, hηκ₀, hηd₀, _, hmid₀⟩ :=
        twoRooted_region_parameters hγ hγsq hα₁ hα₁₂
      obtain ⟨η, hη, hηκ, hηd, hηnear, hmid⟩ :=  show ∃ η' : ℝ, 0 < η' ∧ η' < 2 - κ ∧ η' ≤ δ * ( γ * (α₁ - γ / 2)  : ℝ) ∧ η' ≤ ε * γ ^ 2 / 2 ∧ κ - 2 + η' ≤ -2 - 2 * ε + (1 - δ) * W / (2 * q) by
          have hpos : 0 < ε * γ ^ 2 / 4 := by positivity
          grind 
      obtain ⟨r₀, hr₀, hr₀4, hscale⟩ :=  show ∃ r₀ : ℝ, 0 < r₀ ∧ r₀ ≤ 1 / 4 ∧ ∀ r : ℝ, 0 < r → r ≤ r₀ → 0 < r ^ (1 - δ) ∧ r ^ (1 - δ) ≤ 1 / 4 ∧ r ≤ r ^ (1 - δ) / 2 ∧ 0 < r ^ (1 + ε) ∧ r ^ (1 + ε) ≤ r / 2 by
          have hlim (a : ℝ) (ha : 0 < a) : Tendsto (fun r : ℝ => r ^ a) (nhds 0) (nhds 0) := by
            simpa only [Real.zero_rpow ha.ne'] using (Real.continuous_rpow_const ha.le).continuousAt.tendsto (x := (0 : ℝ))
          have hs : ∀ᶠ r : ℝ in nhds 0,
              r ^ δ < 1 / 2 ∧ r ^ ε < 1 / 2 ∧ r ^ (1 - δ) < 1 / 4 := by
            filter_upwards [(hlim δ hδ).eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
              (hlim ε hε).eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
              (hlim (1 - δ) (sub_pos.mpr hδ1)).eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))]
              with r h1 h2 h3
            grind
          obtain ⟨R, hR, hsmall⟩ := Metric.eventually_nhds_iff.mp hs
          refine ⟨min (R / 2) _, lt_min (by positivity) (by norm_num), min_le_right _ _, ?_⟩
          intro r hr hrr
          obtain ⟨h1, h2, h3⟩ := hsmall (by
              rw [Real.dist_eq, sub_zero, abs_of_pos hr]
              grind [min_le_left])
          have hρ : 0 < r ^ (1 - δ) := Real.rpow_pos_of_pos hr _
          have heq : r = r ^ (1 - δ) * r ^ δ := by
            simp [← Real.rpow_add hr]
          have heq₂ : r ^ (1 + ε) = r * r ^ ε := by simp [Real.rpow_add hr]
          refine ⟨hρ, h3.le, ?_, Real.rpow_pos_of_pos hr _, ?_⟩
          · nlinarith
          nlinarith 
      obtain ⟨Ce, hCe, he⟩ := twoRooted_exterior_bound hX hγ hγ₂ hM α₁ α₂ α₃ hp
      obtain ⟨Ca, hCa, ha⟩ :=  show ∃ C : ℝ, 0 < C ∧ ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 / 2 → ∀ z : ℂ, ‖z‖ ≤ ρ / 2 → gammaHalfTwoRootedMajorantOn P M γ α₁ α₂ α₃ p z (Metric.ball 0 (1 / 2) \ Metric.ball 0 ρ) ≤ ENNReal.ofReal (C * ρ ^ (γ * (Q γ - α₁) - 2)) by
          let a : ℝ := γ * (Q γ - α₁) - 4
          obtain ⟨C₀, hC₀, hsp⟩ := twoRooted_annular_spatial_bound hX hγ hγ₂ hM α₁ α₂ α₃ hp
          obtain ⟨C₁, hC₁, htail⟩ := planar_radial_tail_bound a (by
              linarith)
          let k : ℝ := (2 : ℝ) ^ (|γ * α₂| + |γ ^ 2 / 2 - 2|)
          refine ⟨C₀ * k * C₁, by positivity, ?_⟩
          intro ρ hρ hρ2 z hz
          let B : Set ℂ := Metric.ball 0 (1 / 2) \ Metric.ball 0 ρ
          have hB : MeasurableSet B := measurableSet_ball.diff measurableSet_ball
          have hunit (x : ℂ) (hx : x ∈ B) : ‖x‖ ≤ 1 / 2 := by
            exact (show ‖x‖ < 1 / 2 by simpa using hx.1).le
          have hpoint (x : ℂ) (hx : x ∈ B) :
              ENNReal.ofReal (gammaHalfKernel γ α₁ α₂ α₃ z x / ‖x - z‖ ^ 2) ≤
                ENNReal.ofReal k * ENNReal.ofReal (‖x‖ ^ a) := by
            have hxr : ρ ≤ ‖x‖ := by
              have hh := hx.2
              simp_all
            apply gammaHalf_annular_kernel_bound <;> grind
          exact (((hsp z (by linarith) B hB hunit).trans (mul_le_mul' le_rfl (((setLIntegral_mono' hB hpoint).trans_eq (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top)).trans (mul_le_mul' le_rfl (lintegral_mono_set  fun x hx => hx.2 ))))).trans (mul_le_mul' le_rfl (mul_le_mul' le_rfl (htail ρ hρ)))).trans_eq (by
                  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hC₀.le]
                  grind) 
      obtain ⟨Cs, hCs, hs⟩ :=  show ∃ C : ℝ, 0 < C ∧ ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 / 4 → ∀ z : ℂ, ‖z‖ ≤ ρ → ∀ d : ℝ, 0 < d → gammaHalfTwoRootedMajorantOn P M γ α₁ α₂ α₃ p z (Metric.ball 0 ρ \ Metric.ball z d) ≤ ENNReal.ofReal (C *  d⁻¹  ^ 2 * ρ ^ ((γ / 2 + Q γ - α₁) ^ 2 / (2 * q))) by
          let s : ℝ := (γ / 2 + Q γ - α₁) / (γ * q)
          obtain ⟨hs, hs2, hrange, hopt⟩ := twoRooted_optimized_order hγ hγ₂ hγsq hα₁ hα₁₂ hq
          have hαQ : α₁ < Q γ := by grind [Q]
          obtain ⟨C, hC, hbound⟩ := twoRooted_intermediate_physical_bound α₁ hγ α₂ hγ₂ hX α₃ hM hs hp hs2.le hq hαQ hrange
          have heq :  γ ^ 2 / 2  * s + (γ * (Q γ - α₁) * (q * s) - γ ^ 2 * (q * s) ^ 2 / 2) / q =
              (γ / 2 + Q γ - α₁) ^ 2 / (2 * q) := by
            calc
              _ = γ * (Q γ - α₁ + γ / 2) * s - γ ^ 2 * q * s ^ 2 / 2 := by
                have hq0 : q ≠ 0 := (zero_lt_one.trans hq).ne'
                field_simp
                ring
              _ = _ := hopt
          grind 
      obtain ⟨Cn, hCn, hn⟩ := twoRooted_near_bound α₁ hγ α₂ hγ₂ hX α₃ hM hp
      let C  := 16 * (Ce + Ca + Cs + Cn)
      refine ⟨η, C, r₀, hη, by positivity, hr₀, ?_⟩
      intro z hz hzr
      have hr  := norm_pos_iff.mpr hz
      have hr4 : ‖z‖ ≤ _ := hzr.trans hr₀4
      have hr1 : ‖z‖ ≤ 1 := hr4.trans (by norm_num)
      let ρ  := ‖z‖ ^ (1 - δ)
      let d  := ‖z‖ ^ (1 + ε)
      obtain ⟨hρ, hρ4, hzrhalf, hd, hdrhalf⟩ := hscale ‖z‖ hr hzr
      let B : Fin 4 → Set ℂ := ![(Metric.ball 0 (1 / 2))ᶜ,
        Metric.ball 0 (1 / 2) \ Metric.ball 0 ρ,
        Metric.ball 0 ρ \ Metric.ball z d, Metric.ball z d]
      let E  := κ - 2 + η
      obtain ⟨hpa, hps, hpn⟩ :=  show ( ‖z‖  ^ (1 - δ)) ^ (γ * (Q γ - α₁) - 2) ≤  ‖z‖  ^ (γ * (Q γ - α₁) - 2 + η) ∧  ( ‖z‖  ^ (1 + ε))⁻¹  ^ 2 * ( ‖z‖  ^ (1 - δ)) ^ (W / (2 * q)) ≤  ‖z‖  ^ (γ * (Q γ - α₁) - 2 + η) ∧  ‖z‖  ^ (-γ * α₁) * ( ‖z‖  ^ (1 + ε)) ^ (γ ^ 2 / 2) ≤  ‖z‖  ^ (γ * (Q γ - α₁) - 2 + η) by
          have hκ : γ * (Q γ - α₁) - 2 = γ ^ 2 / 2 - γ * α₁ := by
            grind [Q, hγ.ne']
          have hmono (a b : ℝ) (hab : a ≤ b) :  ‖z‖  ^ b ≤  ‖z‖  ^ a :=
            Real.rpow_le_rpow_of_exponent_ge hr hr1 hab
          refine ⟨?_, ?_, ?_⟩
          · rw [← Real.rpow_mul hr.le]
            apply hmono
            rw [hκ]
            nlinarith only [hηd]
          · have heq :  ( ‖z‖  ^ (1 + ε))⁻¹  ^ 2 * ( ‖z‖  ^ (1 - δ)) ^ (W / (2 * q)) =
                 ‖z‖  ^ (-2 - 2 * ε + (1 - δ) * W / (2 * q)) := by
              rw [inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg (Real.rpow_nonneg hr.le _),
                ← Real.rpow_mul hr.le, ← Real.rpow_mul hr.le, ← Real.rpow_add hr]
              congr 1
              ring
            rw [heq]
            exact hmono _ _ hmid
          · rw [← Real.rpow_mul hr.le, ← Real.rpow_add hr]
            apply hmono
            rw [hκ]
            nlinarith only [hηnear] 
      have hregions i :
          gammaHalfTwoRootedMajorantOn P M γ α₁ α₂ α₃ p z (B i) ≤
            ENNReal.ofReal ( ![Ce, Ca, Cs, Cn]  i * ‖z‖ ^ E) := by
        fin_cases i
        · exact (he z hr4).trans (ENNReal.ofReal_le_ofReal (le_mul_of_one_le_right hCe.le (by
                                                          have hE : E ≤ 0 := by linarith only [hηκ]
                                                          simpa using Real.rpow_le_rpow_of_exponent_ge hr hr1 hE)))
        · exact (ha ρ hρ (hρ4.trans (by norm_num)) z hzrhalf).trans
            (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hpa hCa.le))
        · exact (hs ρ hρ hρ4 z (by linarith only [hzrhalf, hρ]) d hd).trans (ENNReal.ofReal_le_ofReal (by
            change _ * ρ ^ (W / _) ≤ Cs * _
            exact Eq.trans_le (by ring) (mul_le_mul_of_nonneg_left hps hCs.le)))
        · exact (hn z hz hr4 d hd hdrhalf).trans (ENNReal.ofReal_le_ofReal (by
            change _ ≤ Cn * _
            exact Eq.trans_le (by ring) (mul_le_mul_of_nonneg_left hpn hCn.le)))
      exact ((twoRooted_region_cover (z := z) hX α₁ hγ hM hγ₂ α₂ α₃ p B (by
          intro i
          fin_cases i
          · exact measurableSet_ball.compl
          · exact measurableSet_ball.diff measurableSet_ball
          · exact measurableSet_ball.diff measurableSet_ball
          · exact measurableSet_ball) (by
          apply Set.eq_univ_of_forall
          intro x
          rw [Set.mem_iUnion]
          by_cases hx : x ∈ Metric.ball z d
          · exact ⟨3, hx⟩
          by_cases hxρ : x ∈ Metric.ball 0 ρ
          · exact ⟨2, hxρ, hx⟩
          by_cases hxhalf : x ∈ Metric.ball 0 (1 / 2)
          · exact ⟨1, hxhalf, hxρ⟩
          · exact ⟨0, hxhalf⟩)).trans
              (mul_le_mul' le_rfl (Finset.sum_le_sum fun i _ => hregions i))).trans_eq (by
              rw [Fin.sum_univ_four]
              change 16 * (ENNReal.ofReal (Ce * _) + ENNReal.ofReal (Ca * _) +
                ENNReal.ofReal (Cs * _) + ENNReal.ofReal (Cn * _)) = _
              rw [← ENNReal.ofReal_add (by positivity) (by positivity),
                ← ENNReal.ofReal_add (by positivity) (by positivity),
                ← ENNReal.ofReal_add (by positivity) (by positivity), show (16 : ℝ≥0∞) = ENNReal.ofReal (16 : ℝ) by norm_num, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 16)]
              congr 1
              dsimp only [C, E, κ]
              ring) 
  obtain ⟨_, hκ, _⟩ := twoRooted_time_exponent hγ hγsq hα₁ hα₁₂
  apply power_bound_littleO η (4 * ‖p * (p + 1) * (γ ^ 2 / 4) ^ 2‖ * C / ( γ * (Q γ - α₁)  - 2 + η + 1)) r hη hr
  have h := twoRooted_term_power_bound α₁ α₂ α₃ hr hC.le (by linarith) hI
  grind

end DOZZ.Proofs
