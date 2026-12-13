module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
public import Mathlib.Analysis.Normed.Operator.Compact
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.Sequences
public import Mathlib.Tactic

/-!
# Compact perturbation coercivity (Lemma 7.6)
-/

@[expose] public section

noncomputable section

namespace PolyaNeumann

open InnerProductSpace ContinuousLinearMap Filter Topology
open scoped InnerProductSpace

variable {Z Y : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℂ Z] [CompleteSpace Z]
  [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]

/-- **Lemma 7.6, perturbation form.** With `H = α I + C` (`α > 0`, `C` compact) and `S` bounded
and injective, there are `A > 0`, `ε > 0` and `δ > 0` such that
`Re ⟨z, H' z⟩ + A ‖S' z‖² ≥ ε ‖z‖² / 2` whenever `‖H' - H‖ < δ` and `‖S' - S‖ < δ`. -/
theorem compact_perturbation_coercive_nhds (α : ℝ) (hα : 0 < α) (C : Z →L[ℂ] Z)
    (hC : IsCompactOperator C) (S : Z →L[ℂ] Y) (hS : Function.Injective S) :
    ∃ A > 0, ∃ ε > 0, ∃ δ > 0, ∀ (H' : Z →L[ℂ] Z) (S' : Z →L[ℂ] Y),
      ‖H' - ((α : ℂ) • ContinuousLinearMap.id ℂ Z + C)‖ < δ → ‖S' - S‖ < δ →
        ∀ z : Z, ε / 2 * ‖z‖ ^ 2 ≤ (⟪z, H' z⟫_ℂ).re + A * ‖S' z‖ ^ 2 := by
  set H := (α : ℂ) • ContinuousLinearMap.id ℂ Z + C
  -- Base coercivity `ε ‖z‖² ≤ Re ⟨z, H z⟩ + A ‖S z‖²` by contradiction
  obtain ⟨A, hA, ε, hε, hcoerc⟩ : ∃ A > 0, ∃ ε > 0, ∀ z : Z, ε * ‖z‖ ^ 2 ≤ (⟪z, H z⟫_ℂ).re + A * ‖S z‖ ^ 2 := by
    by_contra hcon; push_neg at hcon
    choose z hz using fun n : ℕ => hcon (n + 1) (by positivity) (1 / (n + 1)) (by positivity)
    have hz0 (n : ℕ) : z n ≠ 0 := fun h0 => by have := hz n; simp [h0] at this
    set w : ℕ → Z := fun n => ((‖z n‖⁻¹ : ℝ) : ℂ) • z n
    have hwn (n : ℕ) : ‖w n‖ = 1 := by simp [w, norm_smul, hz0 n]
    have hw (n : ℕ) : (⟪w n, H (w n)⟫_ℂ).re + (n + 1) * ‖S (w n)‖ ^ 2 < 1 / (n + 1) := by
      have h1 : (⟪w n, H (w n)⟫_ℂ).re = ‖z n‖⁻¹ ^ 2 * (⟪z n, H (z n)⟫_ℂ).re := by
        simp only [w, map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal]; simp; ring
      have h2 : ‖S (w n)‖ ^ 2 = ‖z n‖⁻¹ ^ 2 * ‖S (z n)‖ ^ 2 := by simp [w, map_smul, norm_smul, mul_pow]
      rw [h1, h2]
      have hpos : 0 < ‖z n‖⁻¹ ^ 2 := by have := norm_pos_iff.2 (hz0 n); positivity
      have e : ‖z n‖⁻¹ ^ 2 * (1 / ((n : ℝ) + 1) * ‖z n‖ ^ 2) = 1 / ((n : ℝ) + 1) := by have := norm_pos_iff.2 (hz0 n); field_simp
      nlinarith [mul_lt_mul_of_pos_left (hz n) hpos]
    have h1n : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    have hSw : Tendsto (fun n => S (w n)) atTop (𝓝 0) := by
      have hsq : Tendsto (fun n => ‖S (w n)‖ ^ 2) atTop (𝓝 0) :=
        squeeze_zero (fun _ => by positivity) (g := fun n : ℕ => (1 + ‖H‖) * (1 / ((n : ℝ) + 1))) (fun n => by
          have hHb : -‖H‖ ≤ (⟪w n, H (w n)⟫_ℂ).re := by
            have h1 : |(⟪w n, H (w n)⟫_ℂ).re| ≤ ‖H‖ :=
              ((Complex.abs_re_le_norm _).trans (norm_inner_le_norm (w n) (H (w n)))).trans
                ((mul_le_mul_of_nonneg_left (H.le_opNorm (w n)) (norm_nonneg (w n))).trans_eq (by rw [hwn]; ring))
            linarith [neg_abs_le (⟪w n, H (w n)⟫_ℂ).re]
          have hn : 0 < (n : ℝ) + 1 := by positivity
          have : 1 / ((n : ℝ) + 1) ≤ 1 := (div_le_one hn).mpr (by linarith)
          rw [mul_one_div, le_div_iff₀ hn]; nlinarith [hw n]) (by simpa using h1n.const_mul (1 + ‖H‖))
      rw [tendsto_zero_iff_norm_tendsto_zero]
      simpa [Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using (Real.continuous_sqrt.tendsto 0).comp hsq
    -- `w n` is weakly null since `ran S^*` is dense
    have hweak (y : Z) : Tendsto (fun n => ⟪y, w n⟫_ℂ) atTop (𝓝 0) := by
      have hD : Dense (LinearMap.range (adjoint S).toLinearMap : Set Z) := Submodule.dense_iff_topologicalClosure_eq_top.2 <| by
        rw [Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
        intro v hv
        have h0 := (Submodule.mem_orthogonal _ _).1 hv (adjoint S (S v)) ⟨S v, rfl⟩
        rw [adjoint_inner_left, inner_self_eq_zero] at h0; exact hS (by rw [h0, map_zero])
      rw [Metric.tendsto_atTop]; intro δ hδ
      obtain ⟨d, hd, ⟨x, rfl⟩⟩ := Metric.dense_iff.1 hD y (δ / 2) (by positivity)
      have hx : Tendsto (fun n => ⟪adjoint S x, w n⟫_ℂ) atTop (𝓝 0) := by
        simp only [adjoint_inner_left]; simpa [Function.comp_def] using ((innerSL ℂ x).continuous.tendsto 0).comp hSw
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hx (δ / 2) (by positivity)
      refine ⟨N, fun n hn => ?_⟩
      have h1 := hN n hn; rw [dist_zero_right] at h1 ⊢; rw [Metric.mem_ball, dist_comm, dist_eq_norm] at hd
      change ‖y - adjoint S x‖ < δ / 2 at hd
      rw [show ⟪y, w n⟫_ℂ = ⟪y - adjoint S x, w n⟫_ℂ + ⟪adjoint S x, w n⟫_ℂ by rw [inner_sub_left]; ring]
      have h2 : ‖⟪y - adjoint S x, w n⟫_ℂ‖ ≤ ‖y - adjoint S x‖ := by simpa [hwn] using norm_inner_le_norm (y - adjoint S x) (w n)
      linarith [norm_add_le ⟪y - adjoint S x, w n⟫_ℂ ⟪adjoint S x, w n⟫_ℂ]
    -- `C` compact maps weakly null `w` to norm-null `C ∘ w`
    have hCw : Tendsto (fun n => C (w n)) atTop (𝓝 0) := tendsto_of_subseq_tendsto fun ns hns => by
      obtain ⟨a, -, φ, hφ, ha⟩ := (hC.isCompact_closure_image_closedBall 1).tendsto_subseq (x := fun n => C (w (ns n)))
        (fun n => subset_closure ⟨w (ns n), by simp [hwn], rfl⟩)
      have ha0 : a = 0 := by
        have hy (y : Z) : ⟪y, a⟫_ℂ = 0 := tendsto_nhds_unique (((innerSL ℂ y).continuous.tendsto a).comp ha) <| by
          convert (hweak (adjoint C y)).comp (hns.comp hφ.tendsto_atTop) using 1; ext n; simp [adjoint_inner_left]
        simpa using hy a
      exact ⟨φ, ha0 ▸ ha⟩
    have hre : Tendsto (fun n => (⟪w n, C (w n)⟫_ℂ).re) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero] at hCw ⊢
      exact squeeze_zero (fun _ => norm_nonneg _) (fun n => by
        calc ‖(⟪w n, C (w n)⟫_ℂ).re‖ ≤ ‖⟪w n, C (w n)⟫_ℂ‖ := by rw [Real.norm_eq_abs]; exact Complex.abs_re_le_norm _
          _ ≤ ‖w n‖ * ‖C (w n)‖ := norm_inner_le_norm _ _
          _ = ‖C (w n)‖ := by rw [hwn, one_mul]) hCw
    have hle : α + 0 ≤ 0 := le_of_tendsto_of_tendsto' (tendsto_const_nhds.add hre) h1n fun n => by
      have hHw : (⟪w n, H (w n)⟫_ℂ).re = α + (⟪w n, C (w n)⟫_ℂ).re := by
        simp only [H, add_apply, smul_apply, id_apply, inner_add_right, inner_smul_right, inner_self_eq_norm_sq_to_K, hwn, Complex.add_re]; simp
      linarith [hw n, show 0 ≤ ((n : ℝ) + 1) * ‖S (w n)‖ ^ 2 by positivity]
    linarith
  -- Stability under operator-norm perturbations
  set K := 1 + A * (2 * ‖S‖ + 1); set δ := min 1 (ε / (4 * K))
  refine ⟨A, hA, ε, hε, δ, by positivity, fun H' S' hH hS' z => ?_⟩
  have hδ0 : 0 ≤ δ := (norm_nonneg _).trans hS'.le
  have hadj : ‖adjoint S' ∘L S' - adjoint S ∘L S‖ ≤ (2 * ‖S‖ + 1) * δ := by
    rw [show adjoint S' ∘L S' - adjoint S ∘L S = adjoint S' ∘L (S' - S) + (adjoint (S' - S)) ∘L S by rw [map_sub]; simp [comp_sub, sub_comp]]
    have hS'n : ‖S'‖ ≤ ‖S‖ + δ := by linarith [norm_sub_norm_le S' S]
    have hδ1 : δ ≤ 1 := min_le_left _ _
    calc _ ≤ ‖adjoint S'‖ * ‖S' - S‖ + ‖adjoint (S' - S)‖ * ‖S‖ := (norm_add_le _ _).trans (add_le_add (opNorm_comp_le _ _) (opNorm_comp_le _ _))
      _ = ‖S'‖ * ‖S' - S‖ + ‖S' - S‖ * ‖S‖ := by simp only [LinearIsometryEquiv.norm_map]
      _ ≤ (‖S‖ + δ) * δ + δ * ‖S‖ := by gcongr
      _ ≤ (2 * ‖S‖ + 1) * δ := by nlinarith [norm_nonneg S]
  have hsmall : ‖H' - H‖ + A * ‖adjoint S' ∘L S' - adjoint S ∘L S‖ < ε / 2 := by
    have hK0 : 0 < K := by positivity
    have h3 : K * δ ≤ ε / 4 := ((mul_le_mul_of_nonneg_left (min_le_right 1 (ε / (4 * K))) hK0.le)).trans_eq (by field_simp)
    nlinarith [mul_le_mul_of_nonneg_left hadj hA.le]
  have hneg (T : Z →L[ℂ] Z) : -(‖T‖ * ‖z‖ ^ 2) ≤ (⟪z, T z⟫_ℂ).re := by
    have h1 : |(⟪z, T z⟫_ℂ).re| ≤ ‖T‖ * ‖z‖ ^ 2 :=
      ((Complex.abs_re_le_norm _).trans (norm_inner_le_norm z (T z))).trans
        ((mul_le_mul_of_nonneg_left (T.le_opNorm z) (norm_nonneg z)).trans_eq (by ring))
    linarith [neg_abs_le (⟪z, T z⟫_ℂ).re]
  have hsq (T : Z →L[ℂ] Y) : ‖T z‖ ^ 2 = (⟪z, (adjoint T ∘L T) z⟫_ℂ).re := by
    rw [comp_apply, adjoint_inner_right, inner_self_eq_norm_sq_to_K]; norm_cast
  have e1 : (⟪z, H' z⟫_ℂ).re = (⟪z, H z⟫_ℂ).re + (⟪z, (H' - H) z⟫_ℂ).re := by rw [sub_apply, inner_sub_right, Complex.sub_re]; ring
  have e2 : ‖S' z‖ ^ 2 = ‖S z‖ ^ 2 + (⟪z, (adjoint S' ∘L S' - adjoint S ∘L S) z⟫_ℂ).re := by
    rw [hsq S', hsq S, sub_apply, inner_sub_right, Complex.sub_re]; ring
  rw [e1, e2]
  nlinarith [hcoerc z, hneg (H' - H), hneg (adjoint S' ∘L S' - adjoint S ∘L S),
    mul_le_mul_of_nonneg_right hsmall.le (sq_nonneg ‖z‖)]

end PolyaNeumann
