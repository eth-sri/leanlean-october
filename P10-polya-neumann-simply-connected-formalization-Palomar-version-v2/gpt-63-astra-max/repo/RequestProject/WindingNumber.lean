module

public import RequestProject.GreenWinding

/-!
# Winding numbers of closed Lipschitz curves

For a closed Lipschitz curve `γ` (`γ(2π) = γ(0)`) and `z ∉ γ([0, 2π])`:

* `PolyaNeumann.windingNumber_mem_range_intCast`: the winding number is an integer;
* `PolyaNeumann.continuousOn_windingNumber`: it is continuous off the curve;
* `PolyaNeumann.windingNumber_const_of_isPreconnected`: it is constant on preconnected sets
  avoiding the curve.
-/

@[expose] public section

open MeasureTheory Set Filter Metric
open scoped ComplexConjugate Real Topology

noncomputable section

namespace PolyaNeumann

variable {γ : ℝ → ℂ} {K : NNReal} {a b : ℝ} {z : ℂ}

lemma intervalIntegrable_deriv_div (hK : LipschitzWith K γ)
    (hab : a ≤ b) (hz : ∀ θ ∈ Icc a b, γ θ ≠ z) :
    IntervalIntegrable (fun θ => deriv γ θ / (γ θ - z)) volume a b := by
  simp_rw [div_eq_mul_inv]
  refine (int_deriv hK.lipschitzOnWith).mul_continuousOn ?_
  rw [uIcc_of_le hab]
  exact (hK.continuous.sub continuous_const).continuousOn.inv₀ fun t ht => sub_ne_zero.mpr (hz t ht)

/-- Exponentiating a primitive recovers the curve up to a multiplicative constant. -/
lemma exp_neg_integral_mul_eq (hK : LipschitzWith K γ)
    (hab : a ≤ b) (hz : ∀ θ ∈ Icc a b, γ θ ≠ z) :
    ∀ θ ∈ Icc a b,
      Complex.exp (-∫ t in a..θ, deriv γ t / (γ t - z)) * (γ θ - z) = γ a - z := by
  let H x := ∫ t in a..x, deriv γ t / (γ t - z)
  have hi := intervalIntegrable_deriv_div hK hab hz
  have hh : ∃ k, LipschitzOnWith k H (uIcc a b) := by
    obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
      ((hK.continuous.sub continuous_const).continuousOn.inv₀ (fun t ht => sub_ne_zero.mpr (hz t ht)))
    refine lip_primitive hi (M := K * M) ?_
    rw [uIcc_of_le hab]
    intro t ht
    rw [div_eq_mul_inv,norm_mul]
    exact mul_le_mul (norm_deriv_le_of_lipschitz hK) (hM _ ht) (norm_nonneg _) K.coe_nonneg
  obtain ⟨_,he⟩ := (Complex.contDiff_exp (𝕜 := ℝ)).locallyLipschitz.locallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (isCompact_uIcc.image_of_continuousOn hh.choose_spec.continuousOn.neg)
  have hac : AbsolutelyContinuousOnInterval (fun t => Complex.exp (-H t) * (γ t - z)) a b :=
    (he.comp_absolutelyContinuousOnInterval (mapsTo_image _ _)
      hh.choose_spec.absolutelyContinuousOnInterval.neg).smul
        (hK.sub (LipschitzWith.const z)).lipschitzOnWith.absolutelyContinuousOnInterval
  obtain ⟨C,hC⟩ := hac.const_of_ae_hasDerivAt_zero (by
    filter_upwards [hi.ae_hasDerivAt_integral,hK.ae_differentiableAt] with x h hd hx
    have hn := sub_ne_zero.mpr (hz x ((uIcc_of_le hab) ▸ hx))
    convert ((h hx a left_mem_uIcc).neg.cexp).mul (hd.hasDerivAt.sub_const z) using 1
    field_simp;ring)
  intro θ hθ
  rw [← uIcc_of_le hab] at hθ
  simpa [H] using (hC θ hθ).trans (hC a left_mem_uIcc).symm

/-- The winding number of a closed Lipschitz curve about a point off the curve is an
integer. -/
theorem windingNumber_mem_range_intCast {γ : ℝ → ℂ} {K : NNReal} (hK : LipschitzWith K γ)
    (hclosed : γ (2 * π) = γ 0) {z : ℂ} (hz : z ∉ γ '' Icc 0 (2 * π)) :
    windingNumber γ z ∈ range ((↑) : ℤ → ℂ) := by
  have hn : ∀ t ∈ Icc (0:ℝ) (2*π), γ t ≠ z :=
    fun t ht h => hz ⟨_,ht,h⟩
  have he := exp_neg_integral_mul_eq hK Real.two_pi_pos.le hn _ (right_mem_Icc.mpr Real.two_pi_pos.le)
  rw [hclosed] at he
  obtain ⟨n,h⟩ := Complex.exp_eq_one_iff.mp
    (mul_right_cancel₀ (sub_ne_zero.mpr (hn 0 (left_mem_Icc.mpr Real.two_pi_pos.le)))
      (he.trans (one_mul _).symm))
  refine ⟨-n, ?_⟩
  rw [windingNumber,neg_eq_iff_eq_neg.mp h]; push_cast; field_simp

/-- The integral of `γ'/(γ - z)` over an arc avoiding `w` is continuous in `z` at `w`. -/
lemma continuousAt_integral_deriv_div {γ : ℝ → ℂ} {K : NNReal} (hK : LipschitzWith K γ)
    {a b : ℝ} (hab : a ≤ b) {w : ℂ} (hfar : ∀ θ ∈ Icc a b, γ θ ≠ w) :
    ContinuousAt (fun z => ∫ θ in a..b, deriv γ θ / (γ θ - z)) w := by
  obtain ⟨t,ht,hm⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hab)
    (f := fun t => ‖γ t - w‖) (hK.continuous.sub continuous_const).norm.continuousOn
  let ε := ‖γ t - w‖
  have hε : 0 < ε := norm_pos_iff.mpr (sub_ne_zero.mpr (hfar _ ht))
  have hd s (hs : s ∈ Icc a b) : ε ≤ ‖γ s - w‖ := hm hs
  have hfar' : ∀ z ∈ ball w (ε / 2), ∀ θ ∈ Icc a b, ε / 2 ≤ ‖γ θ - z‖ := by
    intro z hz θ hθ
    have h := dist_triangle (γ θ) z w
    rw [dist_eq_norm (γ θ) w, dist_eq_norm (γ θ) z] at h
    linarith [hd θ hθ, mem_ball.mp hz]
  refine intervalIntegral.continuousAt_of_dominated_interval (bound := fun _ => K / (ε / 2))
    ?_ ?_ intervalIntegrable_const ?_
  · exact Eventually.of_forall fun z => ((measurable_deriv γ).div
      (hK.continuous.measurable.sub measurable_const)).aestronglyMeasurable
  · filter_upwards [ball_mem_nhds w (half_pos hε)] with z hz
    refine Eventually.of_forall fun θ hθ => ?_
    rw [uIoc_of_le hab] at hθ
    rw [norm_div]
    exact div_le_div₀ K.coe_nonneg (norm_deriv_le_of_lipschitzWith hK θ) (half_pos hε)
      (hfar' z hz θ ⟨hθ.1.le, hθ.2⟩)
  · refine Eventually.of_forall fun θ hθ => ?_
    rw [uIoc_of_le hab] at hθ
    exact continuousAt_const.div (continuousAt_const.sub continuousAt_id)
      (sub_ne_zero.mpr (hfar θ (Ioc_subset_Icc_self hθ)))

lemma isometry_intCast_complex : Isometry ((↑) : ℤ → ℂ) := by
  refine Isometry.of_dist_eq fun m n => ?_
  rw [Complex.dist_eq, Int.dist_eq, ← Complex.ofReal_intCast, ← Complex.ofReal_intCast,
    ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]

instance : DiscreteTopology (range ((↑) : ℤ → ℂ)) :=
  isometry_intCast_complex.isEmbedding.toHomeomorph.symm.isEmbedding.discreteTopology

/-- The winding number of a closed Lipschitz curve is constant on every preconnected set
avoiding the curve. -/
theorem windingNumber_const_of_isPreconnected {γ : ℝ → ℂ} {K : NNReal}
    (hK : LipschitzWith K γ) (hclosed : γ (2 * π) = γ 0) {S : Set ℂ} (hS : IsPreconnected S)
    (hSγ : Disjoint S (γ '' Icc 0 (2 * π))) {z w : ℂ} (hz : z ∈ S) (hw : w ∈ S) :
    windingNumber γ z = windingNumber γ w := by
  have hsub : S ⊆ (γ '' Icc 0 (2 * π))ᶜ := fun x hx h => disjoint_left.mp hSγ hx h
  exact hS.constant_of_mapsTo (isDiscrete_iff_discreteTopology.mpr inferInstance)
    (fun z hz => (continuousAt_const.mul (continuousAt_integral_deriv_div hK Real.two_pi_pos.le
      (w := z) (fun θ hθ h => hsub hz ⟨θ,hθ,h⟩))).continuousWithinAt)
    (fun x hx => windingNumber_mem_range_intCast hK hclosed (hsub hx)) hz hw

lemma constant_exp {X : Type*} [TopologicalSpace X] {S : Set X} (hs : IsPreconnected S)
    {f : X → ℂ} (hc : ContinuousOn f S) (he : ∀ x ∈ S, Complex.exp (f x) = 1)
    {x y : X} (hx : x ∈ S) (hy : y ∈ S) : f x = f y := by
  have h : MapsTo (fun x => f x / (2*π*Complex.I)) S (range ((↑) : ℤ → ℂ)) := by
    intro t ht
    obtain ⟨n,hn⟩ := Complex.exp_eq_one_iff.mp (he _ ht)
    exact ⟨n,by dsimp; rw [hn]; field_simp⟩
  exact (div_left_inj' (by simp [Real.pi_ne_zero] : (2*π*Complex.I : ℂ) ≠ 0)).mp
    (hs.constant_of_mapsTo (isDiscrete_iff_discreteTopology.mpr inferInstance) (hc.div_const _) h hx hy)

lemma integral_log_branch (hK : LipschitzWith K γ) (hab : a ≤ b) (hz : ∀ θ ∈ Icc a b, γ θ ≠ z)
    {g : ℝ → ℂ} (hg : ContinuousOn g (Icc a b))
    (he : ∀ θ ∈ Icc a b, Complex.exp (g θ - g a) = (γ θ - z)/(γ a - z)) :
    ∫ t in a..b, deriv γ t / (γ t - z) = g b - g a := by
  let H (θ) := ∫ t in a..θ, deriv γ t / (γ t - z)
  have hc : ContinuousOn H (Icc a b) := by
    rw [← uIcc_of_le hab]
    exact intervalIntegral.continuousOn_primitive_interval
      (by rw [uIcc_of_le hab]; exact (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mp (intervalIntegrable_deriv_div hK hab hz))
  have h := constant_exp isPreconnected_Icc ((hg.sub (continuousOn_const (c := g a))).sub hc) (by
    intro θ hθ
    rw [Pi.sub_apply,Pi.sub_apply,sub_eq_add_neg (g θ - _),Complex.exp_add,he _ hθ,mul_comm,← mul_div_assoc,
      show Complex.exp (-H θ) * (γ θ - z) = _ from exp_neg_integral_mul_eq hK hab hz _ hθ,
      div_self (sub_ne_zero.mpr (hz a (left_mem_Icc.mpr hab)))])
    (right_mem_Icc.mpr hab) (left_mem_Icc.mpr hab)
  symm; simpa [H,sub_eq_zero] using h

end PolyaNeumann
