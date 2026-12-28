module

public import DOZZ.GMC.SharpMoments.CoulombCutoffDefs
public import DOZZ.GMC.SharpMoments.SeibergWeight
public import DOZZ.GMC.SharpMoments.CutoffUIConvergenceAux
public import DOZZ.Statements.Hypergeom.PlanarDifferenceKernel
public import DOZZ.Statements.FourPoint.FourPointSExp
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import DOZZ.GMC.SharpMoments.CutoffUIBadLimit
public import DOZZ.GMC.SharpMoments.CutoffUIMoment
public import DOZZ.GMC.Moments.RegularizedScale
public import DOZZ.GMC.FieldChaosConstantTrickConcave
public import DOZZ.GMC.SharpMoments.PaleyZygmund
public import DOZZ.GMC.SharpMoments.PiecesMoment
public import DOZZ.GMC.SharpMoments.CutoffUIBad
public import DOZZ.GMC.SharpMoments.SeibergPieces
public import DOZZ.GMC.SharpMoments.SeibergUniform
public import DOZZ.GMC.SharpMoments.WeightedCutoffCompact
public import DOZZ.GMC.SharpMoments.WeightedLocalSufficiency
public import DOZZ.Statements.Complex.ComplexPolydisc
public import DOZZ.Statements.Complex.RealUpperTail
public import DOZZ.Statements.GMC.GmcRootedMeasure

public section

open MeasureTheory Filter Topology ProbabilityTheory Metric
open scoped ENNReal NNReal

namespace DOZZ.Proofs

/-- The norm of `1 - w * x⁻¹` in terms of `‖x - w‖`. -/
theorem coulombCutoffLimit_norm_one_sub_mul_inv {x w : ℂ} (hx : x ≠ 0) :
    ‖1 - w * x⁻¹‖ = ‖x - w‖ / ‖x‖ := by
  rw [show 1 - w * x⁻¹ = (x - w) / x by field_simp, norm_div]

variable {μ : Measure ℂ} [IsFiniteMeasure μ] {δ : ℝ} {N : ℕ} {Good : Set ℂ}
  (partition : GMCChartPartition) {ρ2 : ℝ} (hGood : MeasurableSet Good) {H : ℂ → ℝ≥0∞}
  {S : Set (ℝ × ((Fin N → ℂ) × (Fin N → ℝ) × ℝ))} (hH : Measurable H) (e L : ℝ) (hρ2 : 0 < ρ2)
  (hS : IsCompact S) (hδ : 0 < δ) (h0 : μ {0} = 0)

include hρ2 hδ

/-- Softening one factor `n / d` to `n / (d + δ)` multiplies it by an exponential `exp w` with
`|w| ≤ |e| δ / ρ2` as soon as `d ≥ ρ2 > 0`. -/
theorem coulombCutoffLimit_factor {n d : ℝ} (hn : 0 < n) (hd : ρ2 ≤ d) :
    ∃ w : ℝ, |w| ≤ |e| * (δ / ρ2) ∧
      ENNReal.rpow (ENNReal.ofReal (n / (d + δ))) e =
        ENNReal.rpow (ENNReal.ofReal (n / d)) e * ENNReal.ofReal (Real.exp w) := by
  have hd0  := lt_of_lt_of_le hρ2 hd
  refine ⟨-(e * Real.log (1 + δ / d)), ?_, ?_⟩
  · rw [abs_neg, abs_mul]
    have ht : 0 ≤ δ / d := by positivity
    have hlog1 : Real.log (1 + δ / d) ≤ δ / d := by
      have := Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + δ / d)
      linarith
    have hdd  := div_le_div_of_nonneg_left hδ.le hρ2 hd
    rw [abs_of_nonneg (Real.log_nonneg (by linarith))]
    bound
  · have h2 : 0 < n / d := by positivity
    rw [coulombWeight_rpow_ofReal _ (by positivity), coulombWeight_rpow_ofReal _ h2,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg h2.le e)]
    congr 1
    rw [show n / (d + δ) = n / d * (d / (d + δ)) by field_simp, Real.mul_rpow h2.le (by positivity), show (d / (d + δ)) ^ e = Real.exp (-(e * Real.log (1 + δ / d))) by
        rw [show d / (d + δ) = (1 + δ / d)⁻¹ by field_simp, Real.rpow_def_of_pos (by positivity), Real.log_inv]
        ring_nf]

/-- Softening a finite product of factors multiplies it by one exponential. -/
theorem coulombCutoffLimit_prod {n E : ℝ} (d : Fin N → ℝ) {e : Fin N → ℝ} (hn : 0 < n) (hd : ∀ k, ρ2 ≤ d k) (he : ∀ k, |e k| ≤ E) :
    ∃ w , |w| ≤ N * E * (δ / ρ2) ∧
      ∏ k, ENNReal.rpow (ENNReal.ofReal (n / (d k + δ))) (e k) =
        (∏ k, ENNReal.rpow (ENNReal.ofReal (n / d k)) (e k)) * ENNReal.ofReal (Real.exp w) := by
  choose w hw hprod using fun k =>
    coulombCutoffLimit_factor (e k) hρ2 hδ hn (hd k)
  refine ⟨∑ k, w k, (Finset.abs_sum_le_sum_abs ..).trans ((Finset.sum_le_sum fun k _ =>
          (hw k).trans (mul_le_mul_of_nonneg_right (he k) (by positivity))).trans_eq (by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring)), ?_⟩
  · rw [Finset.prod_congr rfl fun k _ => hprod k, Finset.prod_mul_distrib, Real.exp_sum,
      ENNReal.ofReal_prod_of_nonneg fun k _ => (Real.exp_pos _).le]

omit hρ2

/-- A convex combination of two softened copies of `W` is within `Wb * (c * exp c) * δ` of `W`. -/
theorem coulombCutoffLimit_combine_sub {W : ℝ≥0∞} {Wb c wF wG : ℝ} {fw iw : ℝ≥0} (hW : W ≤ ENNReal.ofReal Wb) (hWb : 0 ≤ Wb) (hc : 0 ≤ c) (hδ1 : δ ≤ 1) (hfi : fw + iw = 1) (hF : |wF| ≤ c * δ) (hG : |wG| ≤ c * δ) :
    |(fw * (W * ENNReal.ofReal (Real.exp wF)) +
        iw * (W * ENNReal.ofReal (Real.exp wG))).toReal - W.toReal| ≤
      Wb * (c * Real.exp c) * δ := by
  have hWtop  := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hW
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.coe_ne_top (ENNReal.mul_ne_top hWtop ENNReal.ofReal_ne_top)) (ENNReal.mul_ne_top ENNReal.coe_ne_top (ENNReal.mul_ne_top hWtop ENNReal.ofReal_ne_top)), ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.coe_toReal, ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (Real.exp_pos _).le]
  have hfi' : (fw : ℝ) + iw = 1 := by exact_mod_cast hfi
  have hWrb  := ENNReal.toReal_le_of_le_ofReal hWb hW
  have hkey (w : ℝ) : _ → _ ≤ c * δ * _ := fun hw => (show |Real.exp w - 1| ≤ |w| * Real.exp _ by
                      rcases le_total 0 w with hw | hw
                      · rw [abs_of_nonneg hw]
                        have h1  := Real.one_le_exp hw
                        have h2 : (-w + 1) * _ ≤ 1 := (mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) (Real.exp_pos w).le).trans_eq (by simp [← Real.exp_add])
                        grind
                      · rw [abs_of_nonpos hw]
                        have h1  := Real.exp_le_one_iff.mpr hw
                        have h2  := Real.add_one_le_exp w
                        have h3 : 1 ≤ Real.exp (-w) := Real.one_le_exp (by linarith)
                        rw [abs_of_nonpos (by linarith)]
                        nlinarith).trans
                      (mul_le_mul hw (Real.exp_le_exp.mpr (hw.trans (mul_le_of_le_one_right hc hδ1))) (by positivity)
                        (by positivity))
  have hnn : 0 ≤ c * δ * Real.exp c := by positivity
  have hdiff : (fw : ℝ) * (W.toReal * Real.exp wF) + (iw : ℝ) * (W.toReal * Real.exp wG) -
      W.toReal = (fw : ℝ) * W.toReal * (Real.exp wF - 1) +
        (iw : ℝ) * W.toReal * (Real.exp wG - 1) := by
    grind
  rw [hdiff]
  calc _ ≤ fw * W.toReal * |Real.exp wF - 1| + iw * W.toReal * |Real.exp wG - 1| := (abs_add_le _ _).trans_eq (by simp)
    _ ≤ fw * W.toReal * (c * δ * Real.exp c) +
        iw * W.toReal * (c * δ * Real.exp c) := by
        bound
    _ ≤ _ := Eq.trans_le (by grind) ((mul_le_mul_of_nonneg_right hWrb hnn).trans_eq (by ring))

omit hδ

/-- Uniform convergence of the single-chart weight to the Coulomb weight on sets away from the
roots and from infinity. -/
theorem coulombCutoffWeight_sub_coulombWeight_le {Zs E ρ : ℝ} (hZs : 0 ≤ Zs) (hE : 0 ≤ E) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) :
    ∃ L , 0 ≤ L ∧ ∀ γ (α : Fin N → ℝ) z αinf r x,
      0 ≤ r → ∑ j, ‖z j‖ ≤ Zs → (∀ j, |γ * α j| ≤ E) → |γ * αinf| ≤ E →
      ‖x‖ ≤ 1 / ρ → (∀ k, ρ ≤ ‖x - z k‖) → x ≠ 0 →
      coulombCutoffWeight partition γ α z αinf r x ≤ ENNReal.ofReal L ∧
      coulombWeight γ α z αinf x ≤ ENNReal.ofReal L ∧
      |(coulombCutoffWeight partition γ α z αinf r x).toReal -
          (coulombWeight γ α z αinf x).toReal| ≤ L * Real.exp (-r) := by
  set S : ℝ := (N + 1) * E with hS
  set c : ℝ := S / ρ ^ 2 with hc
  set L₀ : ℝ := (1 + 1 / ρ + Zs) / ρ with hL₀
  have hc0 : 0 ≤ c := by positivity
  have hexp1  := Real.one_le_exp hc0
  have hK : 0 ≤ c * Real.exp c := by positivity
  have hL₀0 : 0 ≤ L₀ ^ S := by positivity
  refine ⟨L₀ ^ S * (Real.exp c + c * Real.exp c), by positivity, ?_⟩
  intro γ α z αinf r x hr hz hα hαinf hxρ hxz hx0
  have hδ1 : Real.exp (-r) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hW : coulombWeight γ α z αinf x ≤ ENNReal.ofReal (L₀ ^ S) := by
    refine (coulombWeight_le_bulk α γ z hρ αinf _ hρ1 (by positivity : (0 : ℝ) ≤ 1 / ρ) hxρ hxz).trans (ENNReal.ofReal_le_ofReal ?_)
    exact LE.le.trans (by
            refine Real.rpow_le_rpow (by positivity) ?_ (by positivity)
            rw [hL₀]
            gcongr) (Real.rpow_le_rpow_of_exponent_le (by
        rw [hL₀, le_div_iff₀ hρ]
        have : 0 ≤ 1 / ρ := by positivity
        linarith) ((add_le_add (Finset.sum_le_sum fun j _ => hα j) hαinf).trans_eq (by
                     rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hS]
                     ring)))
  obtain ⟨wF, hwF, hF⟩ := (show ∃ w , |w| ≤ N * E * (Real.exp (-r) / (ρ ^ 2)) ∧ coulombCutoffFiniteWeight γ α z αinf r x = coulombWeight γ α z αinf x * ENNReal.ofReal (Real.exp w) by
      have hn : 0 < normPlus x := lt_of_lt_of_le one_pos (le_max_left _ _)
      obtain ⟨w, hw, hprod⟩ := coulombCutoffLimit_prod (by positivity) (Real.exp_pos (-r)) _ hn (fun k => (pow_le_of_le_one hρ.le hρ1 two_ne_zero).trans (hxz k)) hα
      grind [coulombCutoffFiniteWeight, coulombWeight, mul_right_comm])
  obtain ⟨wG, hwG, hG⟩ := (show ∃ w , |w| ≤ (N + 1) * E * (Real.exp (-r) / ρ ^ 2) ∧ coulombCutoffInfinityWeight γ α z αinf r x⁻¹ = coulombWeight γ α z αinf x * ENNReal.ofReal (Real.exp w) by
      have hxpos  := norm_pos_iff.mpr hx0
      have hρ2 : 0 < ρ ^ 2 := by positivity
      have hρρ : ρ * _ ≤ 1 := (mul_le_mul_of_nonneg_left hxρ hρ.le).trans_eq (by field_simp)
      have hn : 0 < normPlus x⁻¹ := lt_of_lt_of_le one_pos (le_max_left _ _)
      have hdinf : ρ ^ 2 ≤ ‖x⁻¹‖ := by
        rw [norm_inv, ← one_div, le_div_iff₀ hxpos]
        nlinarith
      obtain ⟨w₁, hw₁, hprod⟩ := coulombCutoffLimit_prod hρ2 (Real.exp_pos (-r)) (fun k => ‖1 - z k * x⁻¹‖) hn (by
          intro k
          rw [coulombCutoffLimit_norm_one_sub_mul_inv hx0, le_div_iff₀ hxpos]
          exact (Eq.trans_le (by ring) (mul_le_mul_of_nonneg_left hρρ hρ.le)).trans (by grind)) hα
      obtain ⟨w₂, hw₂, hfac⟩ := coulombCutoffLimit_factor (γ * αinf) hρ2 (Real.exp_pos (-r)) hn hdinf
      refine ⟨w₁ + w₂, (abs_add_le _ _).trans ((add_le_add hw₁ ((hw₂).trans (mul_le_mul_of_nonneg_right hαinf (by positivity)))).trans_eq (by ring)), ?_⟩
      · unfold coulombCutoffInfinityWeight
        rw [hprod, hfac, ← show (∏ k, ENNReal.rpow (ENNReal.ofReal (normPlus x⁻¹ / ‖1 - z k * x⁻¹‖)) (γ * α k)) * ENNReal.rpow (ENNReal.ofReal (normPlus x⁻¹ / ‖x⁻¹‖)) (γ * αinf) = coulombWeight γ α z αinf x by
            have h1 k : normPlus x⁻¹ / ‖1 - z k * x⁻¹‖ = normPlus x / ‖x - z k‖ := by
              grind [coulombCutoffLimit_norm_one_sub_mul_inv, normPlus_inv_identity]
            have h2 : normPlus x⁻¹ / ‖x⁻¹‖ = normPlus x := by
              grind [normPlus_inv_identity, norm_inv]
            unfold coulombWeight
            grind, Real.exp_add,
          ENNReal.ofReal_mul (by positivity)]
        ring)
  have hwF' : |wF| ≤ c * Real.exp (-r) := by
    refine hwF.trans ?_
    rw [hc, hS]
    have : N * E ≤ (N + 1) * E := by linarith
    calc _ ≤ (N + 1) * E * (Real.exp (-r) / ρ ^ 2) := by
          gcongr
      _ = _ := by ring
  have hwG' : |wG| ≤ c * Real.exp (-r) := by
    grind
  have hfi  :=
    partition.sum_one x hx0
  rw [show coulombCutoffWeight partition γ α z αinf r x =
       partition.finiteWeight x  *
          (coulombWeight γ α z αinf x * ENNReal.ofReal (Real.exp wF)) +
         partition.infinityWeight x⁻¹  *
          (coulombWeight γ α z αinf x * ENNReal.ofReal (Real.exp wG)) by
      unfold coulombCutoffWeight
      grind]
  refine ⟨(show (partition.finiteWeight x) * ((coulombWeight γ α z αinf x) * ENNReal.ofReal (Real.exp wF)) + (partition.infinityWeight x⁻¹) * ((coulombWeight γ α z αinf x) * ENNReal.ofReal (Real.exp wG)) ≤ ENNReal.ofReal ((L₀ ^ S) * Real.exp c) by
      have hcδ  := mul_le_of_le_one_right hc0 hδ1
      have hwF  := (le_abs_self wF).trans (hwF'.trans hcδ)
      have hwG  := (le_abs_self wG).trans (hwG'.trans hcδ)
      calc _
          ≤ (partition.finiteWeight x) * ((coulombWeight γ α z αinf x) * ENNReal.ofReal (Real.exp c)) +
            ((partition.infinityWeight x⁻¹) : ℝ≥0∞) * ((coulombWeight γ α z αinf x) * ENNReal.ofReal (Real.exp c)) := by
            gcongr
        _ ≤ _ := Eq.trans_le (by rw [← add_mul, show (partition.finiteWeight x) + ((partition.infinityWeight x⁻¹) : ℝ≥0∞) = 1 by simp [← ENNReal.coe_add, hfi], one_mul]) (LE.le.trans_eq (by gcongr) (ENNReal.ofReal_mul hL₀0).symm)).trans (ENNReal.ofReal_le_ofReal ?_), hW.trans (ENNReal.ofReal_le_ofReal ?_),
    (coulombCutoffLimit_combine_sub (Real.exp_pos _) hW hL₀0 hc0 hδ1 hfi hwF' hwG').trans ?_⟩
  · bound
  · have : L₀ ^ S * 1 ≤ L₀ ^ S * (Real.exp c + c * Real.exp c) := by
      gcongr
      linarith
    simpa using this
  bound

include hGood hH h0

theorem goodPart_lintegral_toReal_eq (hbound : ∀ x ∈ Good, x ≠ 0 → H x ≤ ENNReal.ofReal L) :
    (∫⁻ x in Good, H x ∂μ).toReal = ∫ x in Good, (H x).toReal ∂μ := (integral_toReal hH.aemeasurable (by
                                                                  filter_upwards [ ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.mp h0) , ae_restrict_mem hGood] with x hx0 hx
                                                                  grind [ENNReal.ofReal_lt_top])).symm

theorem goodPart_integrableOn (hbound : ∀ x ∈ Good, x ≠ 0 → H x ≤ ENNReal.ofReal L) :
    IntegrableOn (fun x => (H x).toReal) Good μ := by
  refine Measure.integrableOn_of_bounded (M := max L 0) (by simp)
    (ENNReal.measurable_toReal.comp hH).aestronglyMeasurable ?_
  filter_upwards [ ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.mp h0) , ae_restrict_mem hGood] with x hx0 hx
  rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hbound x hx hx0)).trans_eq ENNReal.toReal_ofReal'

omit hH

/-- The difference of two weighted masses on a region where the weights are uniformly close. -/
theorem goodPart_ofReal_abs_le {μr : Measure ℂ} [IsFiniteMeasure μr] {G F : ℂ → ℝ≥0∞} (hG : Measurable G) (hF : Measurable F) (he : 0 ≤ e) (hbound : ∀ x ∈ Good, x ≠ 0 → G x ≤ ENNReal.ofReal L ∧ F x ≤ ENNReal.ofReal L ∧
      |(G x).toReal - (F x).toReal| ≤ e) (h0r : μr {0} = 0) :
    ENNReal.ofReal |(∫⁻ x in Good, G x ∂μr).toReal - (∫⁻ x in Good, F x ∂μ).toReal| ≤
      ENNReal.ofReal e * μr Good +
        ENNReal.ofReal |∫ x, Good.indicator (fun x => (F x).toReal) x ∂μr -
          ∫ x, Good.indicator (fun x => (F x).toReal) x ∂μ| := by
  have hind (ν : _) : ∫ x, Good.indicator .. ∂ν =
∫ x in Good, (F x).toReal ∂ν := integral_indicator hGood
  rw [goodPart_lintegral_toReal_eq hGood hG L h0r fun x hx hx0 =>
(hbound x hx hx0).1, goodPart_lintegral_toReal_eq hGood hF L h0 fun x hx hx0 =>
 (hbound x hx hx0).2.1, hind, hind]
  have hdiff : |∫ x in Good, (G x).toReal ∂μr - ∫ x in Good, (F x).toReal ∂μr| ≤
      e * (μr Good).toReal := by
    rw [← integral_sub (goodPart_integrableOn hGood hG L h0r fun x hx hx0 => (hbound x hx hx0).1) (goodPart_integrableOn hGood hF L h0r fun x hx hx0 => (hbound x hx hx0).2.1), ← Real.norm_eq_abs]
    refine norm_setIntegral_le_of_norm_le_const_ae (measure_lt_top ..) ?_
    filter_upwards [ ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.mp h0r) , ae_restrict_mem hGood] with x hx0 hx
    simp_all
  have htri : |∫ x in Good, (G x).toReal ∂μr - ∫ x in Good, (F x).toReal ∂μ| ≤
      |∫ x in Good, (G x).toReal ∂μr - ∫ x in Good, (F x).toReal ∂μr| +
        |∫ x in Good, (F x).toReal ∂μr - ∫ x in Good, (F x).toReal ∂μ| := by
    grind
  exact (ENNReal.ofReal_le_ofReal (htri.trans (add_le_add_left hdiff _))).trans (ENNReal.ofReal_add_le.trans_eq (by simp_all))

omit hGood h0

include hS

/-- Admissible compact parameter sets carry a uniform small admissible order: a positive order
admissible at every root charge, at its positive part, and at the positive part of the charge at
infinity, together with a uniform root separation. -/
theorem cutoffUI_uniform_order (hadm : ∀ c ∈ S, 0 < c.1 ∧ c.1 < 2 ∧ Function.Injective c.2.1 ∧
      (∀ k, c.2.2.1 k < Q c.1) ∧ c.2.2.2 < Q c.1) :
    ∃ tst , 0 < tst ∧
      (∀ c ∈ S, ∀ k, 0 < weightedCutoffSlack (c.1, c.2.2.1 k, tst)) ∧
      (∀ c ∈ S, ∀ k, 0 < weightedCutoffSlack (c.1, max (c.2.2.1 k) 0, tst)) ∧
      (∀ c ∈ S, 0 < weightedCutoffSlack (c.1, max c.2.2.2 0, tst)) ∧
      ∃ ρs , 0 < ρs ∧ ρs ≤ 1 ∧ ∀ c ∈ S, ∀ j k, j ≠ k → 2 * ρs ≤ ‖c.2.1 j - c.2.1 k‖ := by
  classical
  have hne : ∀ c _, _ := fun c hc => (hadm c hc).1.ne'
  have hconton (f : _ → ℝ) : (∀ c _, ContinuousAt f c) → ContinuousOn f S := fun hf c hc => (hf c hc).continuousWithinAt
  have hQpos : ∀ c ∈ S, 0 < Q c.1 := fun c hc => by
    have := (hadm c hc).1
    rw [Q]
    positivity
  have e1 : ∀ᶠ m in _, ∀ c ∈ S, m ≤ 4 / c.1 ^ 2 :=
    eventually_le_of_isCompact_of_pos hS (hconton _ fun c hc => by
      have h := hne c hc
      fun_prop (disch := positivity)) fun c hc => by
        have := (hadm c hc).1
        positivity
  have e2 k  := eventually_le_of_isCompact_of_pos hS (hconton _ fun c hc => by
       have h := hne c hc
       simp only [Q]
       fun_prop) fun c hc =>
         mul_pos (div_pos two_pos (hadm c hc).1)
           (sub_pos.mpr (max_lt ((hadm c hc).2.2.2.1 k) (hQpos c hc)))
  have e3 : ∀ᶠ m in _, ∀ c ∈ S, m ≤ 2 / c.1 * (Q c.1 - max c.2.2.2 0) :=
    eventually_le_of_isCompact_of_pos hS (hconton _ fun c hc => by
      have h := hne c hc
      simp only [Q]
      fun_prop) fun c hc =>
        mul_pos (div_pos two_pos (hadm c hc).1)
          (sub_pos.mpr (max_lt (hadm c hc).2.2.2.2 (hQpos c hc)))
  have e4 j k : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      j ≠ k → ∀ c ∈ S, 2 * ε ≤ ‖c.2.1 j - c.2.1 k‖ := by
    by_cases hjk : j = k
    · apply Eventually.of_forall <;> grind
    · filter_upwards [eventually_le_of_isCompact_of_pos hS
        
        (by fun_prop)
        fun c hc => half_pos (norm_pos_iff.mpr (sub_ne_zero.mpr
          ((hadm c hc).2.2.1.ne hjk)))] with ε hε _ c hc
      grind
  obtain ⟨m, h1, h2, h3, h4, hm0, hm1⟩ := (e1.and ((eventually_all.mpr e2).and (e3.and
    ((eventually_all.mpr fun j => eventually_all.mpr (e4 j)).and (Ioo_mem_nhdsGT
      (show (0 : ℝ) < 1 by norm_num)))))).exists
  refine ⟨m / 2, half_pos hm0, ?_, ?_, ?_, m, hm0, hm1.le, fun c hc j k hjk => h4 j k hjk c hc⟩
  · intro c hc k
    obtain ⟨hγ0, hγ2, -, hαQ, -⟩ := hadm c hc
    refine (weightedCutoffSlack_pos_iff).mpr ⟨hγ0, hγ2, hαQ k, half_pos hm0, lt_min ?_ ?_⟩
    · linarith [h1 c hc]
    · have hle : 2 / c.1 * (Q c.1 - max ..) ≤ _ * (Q c.1 - c.2.2.1 k) :=
        mul_le_mul_of_nonneg_left (by linarith [le_max_left (c.2.2.1 k) 0])
          (by positivity)
      linarith [h2 k c hc]
  · intro c hc k
    obtain ⟨hγ0, hγ2, -, hαQ, -⟩ := hadm c hc
    refine (weightedCutoffSlack_pos_iff).mpr ⟨hγ0, hγ2, max_lt (hαQ k) (hQpos c hc),
      half_pos hm0, lt_min ?_ ?_⟩
    · linarith [h1 c hc]
    · linarith [h2 k c hc]
  · intro c hc
    obtain ⟨hγ0, hγ2, -, -, hαinf⟩ := hadm c hc
    refine (weightedCutoffSlack_pos_iff).mpr ⟨hγ0, hγ2, max_lt hαinf (hQpos c hc),
      half_pos hm0, lt_min ?_ ?_⟩
    · linarith [h1 c hc]
    · linarith [h3 c hc]

/-- Regularized Coulomb masses converge in probability to the Coulomb masses of the limiting
chaos, uniformly over compact admissible parameter sets: the convergence half of the
extended-Seiberg cutoff uniform integrability. -/
theorem regularizedCoulombMass_tendstoInProbability_uniform {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Distr} (hX : IsEquatorGFF P X) {Xc : Ω → ℂ → ℝ → ℝ} (hXc : IsCircleAverage P X Xc) {Mfam : ℝ → Ω → Measure ℂ} (hMfam : ∀ γ ∈ Set.Ioo (0 : ℝ) 2, IsGMCOf P X γ (Mfam γ)) (hadm : ∀ c ∈ S, 0 < c.1 ∧ c.1 < 2 ∧ Function.Injective c.2.1 ∧
      (∀ k, c.2.2.1 k < Q c.1) ∧ c.2.2.2 < Q c.1) :
    ∀ ε : ℝ≥0∞, 0 < ε → Tendsto (fun r : ℝ => ⨆ c ∈ S, P {ω | ε ≤ edist
        (regularizedCoulombMass P Xc c.1 partition c.2.2.1 c.2.1 c.2.2.2 r ω).toReal
        (coulombMass c.1 (Mfam c.1 ω) c.2.2.1 c.2.1 c.2.2.2).toReal})
      atTop (𝓝 0) := by
  classical
  let _ : IsProbabilityMeasure P := hX.1
  intro ε hε
  -- uniform parameters
  obtain ⟨tst, htst, hroot, hrootp, hinf, ρs, hρs, hρs1, hsep⟩ := cutoffUI_uniform_order (S := S) hS hadm
  obtain ⟨ρ1, hρ1, A1, hA1, κ1, hκ1, hbad1⟩ := cutoffUI_bad_cutoff_moment_le (P := P) (X := X) (Xc := Xc) (N := N) (S := S) hX hXc partition hS htst hroot hinf hρs hρs1 hsep
  obtain ⟨ρ2, hρ2, A2, hA2, κ2, hκ2, hbad2⟩ := cutoffUI_bad_limit_moment_le (P := P) (X := X) (Xc := Xc) (Mfam := Mfam) (S := S) hX hXc N hS htst hinf hMfam hrootp hρs hρs1 hsep
  obtain ⟨Zs0, hZs0⟩ := hS.exists_bound_of_continuousOn
    (f := fun c : ℝ × ((Fin N → ℂ) × (Fin N → ℝ) × ℝ) => ∑ j, ‖c.2.1 j‖) (by fun_prop)
  obtain ⟨E0, hE0⟩ := hS.exists_bound_of_continuousOn
    (f := fun c : ℝ × ((Fin N → ℂ) × (Fin N → ℝ) × ℝ) =>
      ∑ j, |c.1 * c.2.2.1 j| + |c.1 * c.2.2.2|) (by fun_prop)
  set Zs : ℝ := max Zs0 0 with hZsdef
  set E : ℝ := max E0 0 with hEdef
  have hZs : 0 ≤ Zs := le_max_right _ _
  have hE : 0 ≤ E := le_max_right _ _
  have hZc : ∀ c ∈ S, ∑ j, ‖c.2.1 j‖ ≤ Zs := fun c hc => by
    grind [Real.norm_eq_abs, abs_of_nonneg]
  have hEsum : ∀ c ∈ S, ∑ j, |c.1 * c.2.2.1 j| + |c.1 * c.2.2.2| ≤ E := fun c hc => by
    grind [Real.norm_eq_abs, abs_of_nonneg]
  have hEα : ∀ c ∈ S, ∀ j, |c.1 * c.2.2.1 j| ≤ E := fun c hc j => by
    have := Finset.single_le_sum (f := fun j => |c.1 * c.2.2.1 j|) (fun j _ => abs_nonneg _)
      (Finset.mem_univ j)
    grind
  have hEinf : ∀ c ∈ S, |c.1 * c.2.2.2| ≤ E := fun c hc => by
    have := Finset.sum_nonneg (fun j (_ : j ∈ Finset.univ) => abs_nonneg (c.1 * c.2.2.1 j))
    grind
  set Γ : Set ℝ := (fun c : ℝ × ((Fin N → ℂ) × (Fin N → ℝ) × ℝ) => c.1) '' S with hΓdef
  have hΓ : IsCompact Γ := hS.image continuous_fst
  have hΓ2 : Γ ⊆ Set.Ioo 0 2 := by
    grind
  -- the threshold
  set e : ℝ := (min ε 1).toReal with hedef
  have hmin1 : min ε 1 ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (by simp)
  have he : 0 < e := ENNReal.toReal_pos (by positivity) hmin1
  have hεe : ENNReal.ofReal e ≤ ε := by
    simp [hedef]
  set a : ℝ≥0∞ := ENNReal.ofReal (e / 3) with ha
  have ha0 : a ≠ 0 := (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  have hat : a ≠ ⊤ := ENNReal.ofReal_ne_top
  have hat0 : a ^ tst ≠ 0 := (ENNReal.rpow_pos (pos_iff_ne_zero.mpr ha0) hat).ne'
  have hatt : a ^ tst ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg htst.le hat
  refine ENNReal.tendsto_atTop_zero.mpr fun θ hθ => ?_
  -- choose the radius of the bad region
  have hT : ∀ (A : ℝ≥0∞) (κ : ℝ), A ≠ ⊤ → 0 < κ →
      Tendsto (fun ρ : ℝ => A * ENNReal.ofReal (ρ ^ κ)) (𝓝[>] 0) (𝓝 0) := by
    intro A κ hA hκ
    have h0 : Tendsto (fun ρ : ℝ => ρ ^ κ) (𝓝[>] 0) (𝓝 0) := by
      have h0' : Tendsto (fun ρ : ℝ => ρ ^ κ) (𝓝[>] 0) (𝓝 ((0 : ℝ) ^ κ)) :=
        ((Real.continuousAt_rpow_const 0 κ (Or.inr hκ.le)).tendsto).mono_left
          nhdsWithin_le_nhds
      grind [Real.zero_rpow]
    have h1 := ENNReal.Tendsto.const_mul (ENNReal.tendsto_ofReal h0) (Or.inr hA)
    simpa using h1
  set δ1 : ℝ≥0∞ := θ / 3 * a ^ tst with hδ1
  have hδ1pos : 0 < δ1 := ENNReal.mul_pos (ENNReal.div_pos hθ.ne' (by norm_num)).ne' hat0
  obtain ⟨ρ, ⟨hρb1, hρb2⟩, hρint⟩ := (((hT A1 κ1 hA1.ne hκ1).eventually (Iio_mem_nhds hδ1pos)).and
    ((hT A2 κ2 hA2.ne hκ2).eventually (Iio_mem_nhds hδ1pos))).and
    (Ioo_mem_nhdsGT (lt_min (lt_min hρ1 hρ2) one_pos)) |>.exists
  have hρ : 0 < ρ := hρint.1
  have hρle1 : ρ ≤ ρ1 := (hρint.2.le.trans (min_le_left _ _)).trans (min_le_left _ _)
  have hρle2 : ρ ≤ ρ2 := (hρint.2.le.trans (min_le_left _ _)).trans (min_le_right _ _)
  have hρ1' : ρ ≤ 1 := hρint.2.le.trans (by simp)
  -- the good part
  obtain ⟨L, hL0, hL⟩ := coulombCutoffWeight_sub_coulombWeight_le (N := N) partition hZs hE hρ hρ1'
  set L2 : ℝ := ((1 + 1 / ρ + Zs) / ρ) ^ ((N + 1) * E) with hL2
  have hUL1 := equatorGFF_GMC_uniform_L1 (P := P) (X := X) (Xc := Xc) (Mfam := Mfam) (K := closedBall 0 (1 / ρ)) hX hXc hMfam Γ hΓ hΓ2 (isCompact_closedBall _ _) L2
  set Sρ : ℝ → ℝ≥0∞ := fun r => ⨆ γ ∈ Γ, ⨆ (f : ℂ → ℝ) (_ : Measurable f)
      (_ : ∀ x, |f x| ≤ L2) (_ : ∀ x ∉ closedBall (0 : ℂ) (1 / ρ), f x = 0),
      ∫⁻ ω, ENNReal.ofReal |∫ x, f x ∂regularizedGMC P Xc γ r ω - ∫ x, f x ∂Mfam γ ω| ∂P
    with hSρ
  have hrefFin  := gmcReferenceMeasure_univ_ne_top
  have hT3 : Tendsto (fun r : ℝ => ENNReal.ofReal (L * Real.exp (-r)) *
      gmcReferenceMeasure Set.univ + Sρ r) atTop (𝓝 0) := by
    have h1 : Tendsto (fun r : ℝ => L * Real.exp (-r)) atTop (𝓝 0) := by
      have := (Real.tendsto_exp_neg_atTop_nhds_zero).const_mul L
      rwa [mul_zero] at this
    have h2 := ENNReal.Tendsto.mul_const (ENNReal.tendsto_ofReal h1) (Or.inr hrefFin)
    rw [ENNReal.ofReal_zero, zero_mul] at h2
    simpa using h2.add hUL1
  set δ3 : ℝ≥0∞ := θ / 3 * a with hδ3
  have hδ3pos : 0 < δ3 := ENNReal.mul_pos (ENNReal.div_pos hθ.ne' (by norm_num)).ne' ha0
  obtain ⟨r0, hr0⟩ := eventually_atTop.mp ((hT3.eventually (Iio_mem_nhds hδ3pos)))
  refine ⟨max r0 (Real.log (1 / ρ)), fun r hr => iSup₂_le fun c hc => ?_⟩
  have hrr0 : r0 ≤ r := (le_max_left _ _).trans hr
  have hrlog : Real.log (1 / ρ) ≤ r := (le_max_right _ _).trans hr
  have hr0' : 0 ≤ r := le_trans (Real.log_nonneg (by rw [le_div_iff₀ hρ]; linarith)) hrlog
  obtain ⟨hγ0, hγ2, -, -, -⟩ := hadm c hc
  set M : Ω → Measure ℂ := Mfam c.1 with hMdef
  have hM : IsGMCOf P X c.1 M := hMfam c.1 ⟨hγ0, hγ2⟩
  set Bad : Set ℂ := coulombBadRegion c.2.1 ρ with hBad
  have hBadm : MeasurableSet Bad := measurableSet_coulombBadRegion c.2.1 ρ
  set G : ℂ → ℝ≥0∞ := coulombCutoffWeight partition c.1 c.2.2.1 c.2.1 c.2.2.2 r with hG
  set F : ℂ → ℝ≥0∞ := coulombWeight c.1 c.2.2.1 c.2.1 c.2.2.2 with hF
  have hGm : Measurable G := measurable_coulombCutoffWeight _ _ _ _ _ _
  have hFm : Measurable F := measurable_coulombWeight _ _ _ _
  set badr : Ω → ℝ≥0∞ := fun ω => ∫⁻ x in Bad, G x ∂regularizedGMC P Xc c.1 r ω with hbadr
  set goodr : Ω → ℝ≥0∞ := fun ω => ∫⁻ x in Badᶜ, G x ∂regularizedGMC P Xc c.1 r ω with hgoodr
  set badl : Ω → ℝ≥0∞ := fun ω => ∫⁻ x in Bad, F x ∂M ω with hbadl
  set goodl : Ω → ℝ≥0∞ := fun ω => ∫⁻ x in Badᶜ, F x ∂M ω with hgoodl
  -- moments of the bad parts
  have hB1 : ∫⁻ ω, badr ω ^ tst ∂P ≤ A1 * ENNReal.ofReal (ρ ^ κ1) :=
    hbad1 c hc ρ hρ hρle1 r hrlog
  have hB2 : ∫⁻ ω, badl ω ^ tst ∂P ≤ A2 * ENNReal.ofReal (ρ ^ κ2) :=
    hbad2 c hc ρ hρ hρle2
  -- measurability
  have hsetm : ∀ (s : Set ℂ) (hs : MeasurableSet s) (f : ℂ → ℝ≥0∞) (hf : Measurable f) (r' : ℝ),
      Measurable fun ω => ∫⁻ x in s, f x ∂regularizedGMC P Xc c.1 r' ω := by
    intro s hs f hf r'
    have h := (Measure.measurable_lintegral (hf.indicator hs)).comp
      (regularizedGMC_measurable (P := P) (X := X) (Xc := Xc) c.1 r' hX hXc)
    convert h using 1
    funext ω
    simp [lintegral_indicator hs]
  have hbadrm : AEMeasurable badr P := (hsetm Bad hBadm G hGm r).aemeasurable
  have hgoodrm : AEMeasurable goodr P := (hsetm Badᶜ hBadm.compl G hGm r).aemeasurable
  have hbadlm : AEMeasurable badl P :=
    gmc_setLIntegral_aemeasurable (P := P) (X := X) (γ := c.1) (M := M) (f := F) (s := Bad) hX hγ0 hγ2 hM hFm hBadm
  have hgoodlm : AEMeasurable goodl P :=
    gmc_setLIntegral_aemeasurable (P := P) (X := X) (γ := c.1) (M := M) (f := F) (s := Badᶜ) hX hγ0 hγ2 hM hFm hBadm.compl
  -- finiteness
  have hfin_of_moment : ∀ f : Ω → ℝ≥0∞, AEMeasurable f P → ∫⁻ ω, f ω ^ tst ∂P < ⊤ →
      ∀ᵐ ω ∂P, f ω ≠ ⊤ := by
    intro f hf hint
    filter_upwards [ae_lt_top' (hf.pow_const tst) hint.ne] with ω hω htop
    grind [ENNReal.top_rpow_of_pos]
  have hbr  := hfin_of_moment badr hbadrm
    (lt_of_le_of_lt hB1 (ENNReal.mul_lt_top hA1 ENNReal.ofReal_lt_top))
  have hbl  := hfin_of_moment badl hbadlm
    (lt_of_le_of_lt hB2 (ENNReal.mul_lt_top hA2 ENNReal.ofReal_lt_top))
  -- bounds on the good region
  have hgoodbd : ∀ x ∈ Badᶜ, x ≠ 0 → G x ≤ ENNReal.ofReal L ∧ F x ≤ ENNReal.ofReal L ∧
      |(G x).toReal - (F x).toReal| ≤ L * Real.exp (-r) := by
    intro x hx hx0
    rw [mem_coulombBadRegion_compl] at hx
    exact hL c.1 c.2.2.1 c.2.1 c.2.2.2 r x hr0' (hZc c hc) (hEα c hc) (hEinf c hc) hx.1 hx.2 hx0
  have hFbulk : ∀ x ∈ Badᶜ, F x ≤ ENNReal.ofReal L2 := by
    intro x hx
    rw [mem_coulombBadRegion_compl] at hx
    refine (coulombWeight_le_bulk c.2.2.1 c.1 c.2.1 hρ c.2.2.2 _ hρ1' (by positivity) hx.1 hx.2).trans (ENNReal.ofReal_le_ofReal (real_rpow_le_rpow_of_le_of_le ?_ ?_ ?_ ?_))
    · rw [le_div_iff₀ hρ]
      have : (1 : ℝ) ≤ 1 / ρ := by rw [le_div_iff₀ hρ]; linarith
      linarith [Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => norm_nonneg (c.2.1 j)]
    · exact div_le_div_of_nonneg_right (by linarith [hZc c hc]) hρ.le
    · exact add_nonneg (by positivity) (abs_nonneg _)
    · linarith [hEsum c hc, ((Finset.sum_le_sum fun j _ => hEα c hc j).trans_eq (by simp) : ∑ j, |c.1 * c.2.2.1 j| ≤ N * E), hEinf c hc]
  have hfinr : ∀ᵐ ω ∂P, IsFiniteMeasure (regularizedGMC P Xc c.1 r ω) :=
    regularizedGMC_finite_ae P X hX Xc hXc c.1 r
  have hgr : ∀ᵐ ω ∂P, goodr ω ≠ ⊤ := by
    filter_upwards [hfinr] with ω hω
    have hne0 : ∀ᵐ x ∂(regularizedGMC P Xc c.1 r ω).restrict Badᶜ, x ≠ 0 :=
      ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.mp
        (regularizedGMC_singleton_eq_zero (P := P) Xc c.1 r ω 0))
    refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := L))
      (measure_ne_top (regularizedGMC P Xc c.1 r ω) Badᶜ)) ?_
    rw [hgoodr]
    simp only []
    rw [← setLIntegral_const]
    refine lintegral_mono_ae ?_
    filter_upwards [hne0, ae_restrict_mem hBadm.compl] with x hx0 hx
    exact (hgoodbd x hx hx0).1
  have hgl : ∀ᵐ ω ∂P, goodl ω ≠ ⊤ := by
    refine Eventually.of_forall fun ω => ?_
    have := hM.1 ω
    refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := L2))
      (measure_ne_top (M ω) Badᶜ)) ?_
    rw [hgoodl]
    simp only []
    rw [← setLIntegral_const]
    exact setLIntegral_mono' hBadm.compl fun x hx => hFbulk x hx
  -- the splitting
  have hZr : ∀ᵐ ω ∂P, regularizedCoulombMass P Xc c.1 partition c.2.2.1 c.2.1 c.2.2.2 r ω =
      badr ω + goodr ω := Eventually.of_forall fun ω => by
    rw [(fun γ partition α z αinf r ω => regularizedCoulombMass_eq_lintegral (P := P) (X := X) (Xc := Xc) γ hX partition α z hXc αinf r ω), hbadr, hgoodr]
    exact (lintegral_add_compl _ hBadm).symm
  have hZ : ∀ᵐ ω ∂P, coulombMass c.1 (M ω) c.2.2.1 c.2.1 c.2.2.2 = badl ω + goodl ω :=
    Eventually.of_forall fun ω => by
      rw [coulombMass_eq_lintegral_coulombWeight, hbadl, hgoodl]
      exact (lintegral_add_compl _ hBadm).symm
  have hgm : AEMeasurable (fun ω => ENNReal.ofReal |(goodr ω).toReal - (goodl ω).toReal|) P :=
    ENNReal.measurable_ofReal.comp_aemeasurable (by fun_prop)
  refine (prob_edist_le_of_split (P := P) (badr := badr) (badl := badl) (goodr := goodr) (goodl := goodl) htst hZr hZ hbr hbl hgr hgl hbadrm hbadlm hgm he hεe).trans ?_
  -- the good part in L¹
  set h : ℂ → ℝ := Badᶜ.indicator (fun x => (F x).toReal) with hh
  have hhm : Measurable h := (ENNReal.measurable_toReal.comp hFm).indicator hBadm.compl
  have hhb : ∀ x, |h x| ≤ L2 := by
    intro x
    by_cases hx : x ∈ Badᶜ
    · rw [hh, Set.indicator_of_mem hx, abs_of_nonneg ENNReal.toReal_nonneg]
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hFbulk x hx)).trans_eq (ENNReal.toReal_ofReal (by positivity))
    · rw [hh, Set.indicator_of_notMem hx, abs_zero]
      positivity
  have hhK : ∀ x ∉ closedBall (0 : ℂ) (1 / ρ), h x = 0 := by
    intro x hx
    have hxB : x ∉ Badᶜ := by
      rw [mem_coulombBadRegion_compl]
      rintro ⟨h1, -⟩
      exact hx (by rwa [mem_closedBall, dist_zero_right])
    rw [hh, Set.indicator_of_notMem hxB]
  have hatom0  := gmc_singleton_mass_eq_zero_ae P X hX c.1 hγ0 hγ2 M hM 0
  have hgoodL1 : ∫⁻ ω, ENNReal.ofReal |(goodr ω).toReal - (goodl ω).toReal| ∂P ≤
      ENNReal.ofReal (L * Real.exp (-r)) * gmcReferenceMeasure Set.univ + Sρ r := by
    have hpt : ∀ᵐ ω ∂P, ENNReal.ofReal |(goodr ω).toReal - (goodl ω).toReal| ≤
        ENNReal.ofReal (L * Real.exp (-r)) * regularizedGMC P Xc c.1 r ω Badᶜ +
          ENNReal.ofReal |∫ x, h x ∂regularizedGMC P Xc c.1 r ω - ∫ x, h x ∂M ω| := by
      filter_upwards [hfinr, hatom0] with ω hω h0
      have := hM.1 ω
      exact goodPart_ofReal_abs_le (Good := Badᶜ) (G := G) (F := F) hBadm.compl (L * Real.exp (-r)) L h0 hGm hFm (by positivity) hgoodbd (regularizedGMC_singleton_eq_zero (P := P) Xc c.1 r ω 0)
    have hmass : ∫⁻ ω, regularizedGMC P Xc c.1 r ω Badᶜ ∂P ≤ gmcReferenceMeasure Set.univ := by
      have h1 := regularizedGMC_lintegral_test_eq_reference (P := P) (X := X) (Xc := Xc) (φ := Badᶜ.indicator fun _ => 1) c.1 r hX hXc (measurable_const.indicator hBadm.compl)
      simp only [lintegral_indicator_const hBadm.compl, one_mul] at h1
      rw [h1]
      exact measure_mono (Set.subset_univ _)
    have hdiff : ∫⁻ ω, ENNReal.ofReal |∫ x, h x ∂regularizedGMC P Xc c.1 r ω - ∫ x, h x ∂M ω|
        ∂P ≤ Sρ r := by
      rw [hSρ]
      refine le_iSup_of_le c.1 ?_
      refine le_iSup_of_le ⟨c, hc, rfl⟩ ?_
      refine le_iSup_of_le h ?_
      refine le_iSup_of_le hhm ?_
      refine le_iSup_of_le hhb ?_
      exact le_iSup_of_le hhK le_rfl
    exact (lintegral_mono_ae hpt).trans (Eq.trans_le (by
       have hMm : AEMeasurable (fun ω => regularizedGMC P Xc c.1 r ω Badᶜ) P :=
         ((Measure.measurable_coe hBadm.compl).comp
           (regularizedGMC_measurable (P := P) (X := X) (Xc := Xc) c.1 r hX hXc)).aemeasurable
       have hmm : AEMeasurable (fun ω => ENNReal.ofReal (L * Real.exp (-r)) *
           regularizedGMC P Xc c.1 r ω Badᶜ) P := aemeasurable_const.mul hMm
       rw [lintegral_add_left' hmm, lintegral_const_mul'' _ hMm]) (add_le_add (mul_le_mul' le_rfl hmass) hdiff))
  -- assemble the three probabilities
  have hp1 : (∫⁻ ω, badr ω ^ tst ∂P) / a ^ tst ≤ θ / 3 := by
    refine ENNReal.div_le_of_le_mul ?_
    exact hB1.trans (le_of_lt (by simpa [hδ1, mul_comm] using hρb1))
  have hp2 : (∫⁻ ω, badl ω ^ tst ∂P) / a ^ tst ≤ θ / 3 := by
    refine ENNReal.div_le_of_le_mul ?_
    exact hB2.trans (le_of_lt (by simpa [hδ1, mul_comm] using hρb2))
  have hp3 : (∫⁻ ω, ENNReal.ofReal |(goodr ω).toReal - (goodl ω).toReal| ∂P) / a ≤ θ / 3 := by
    refine ENNReal.div_le_of_le_mul ?_
    exact hgoodL1.trans (le_of_lt (by simpa [hδ3, mul_comm] using hr0 r hrr0))
  exact (add_le_add (add_le_add hp1 hp2) hp3).trans_eq (ENNReal.add_thirds θ)

end DOZZ.Proofs
