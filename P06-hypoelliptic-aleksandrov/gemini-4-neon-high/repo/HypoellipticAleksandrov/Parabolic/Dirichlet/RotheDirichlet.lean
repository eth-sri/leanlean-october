module

public import HypoellipticAleksandrov.Parabolic.Dirichlet.HormanderInteriorRegularity
public import HypoellipticAleksandrov.Parabolic.ScalarDirichletData
public import Mathlib.Analysis.InnerProductSpace.LaxMilgram
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.Normed.Module.WeakDual
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Data.Finsupp.Encodable

/-!
# Parabolic Dirichlet solvability via Rothe's method and Hörmander hypoellipticity

Solves `∂ₜw + a : D²w + b · ∇w = F` on `(r₀, r₁) × Ω` with zero parabolic boundary values
via backward-Euler time discretization (Lax–Milgram on `H₀¹(Ω)`), smooth convex barrier
comparison (`g(s) = s² / (s + 1)` for `s > 0`), weak `L²` compactness, and Hörmander
interior hypoellipticity.
-/

@[expose] public section
noncomputable section

open Filter MeasureTheory Set Topology
open scoped BigOperators ENNReal MatrixOrder Matrix.Norms.Elementwise RealInnerProductSpace

namespace HypoellipticAleksandrov.Parabolic.Dirichlet
open PDE

/-! ## Part 1: Smooth convex positive-part cutoff `g(s) = s² / (s + 1)` -/

private def posCut (s : ℝ) : ℝ := if s ≤ 0 then 0 else s ^ 2 / (s + 1)
private def posCutDeriv (s : ℝ) : ℝ := if s ≤ 0 then 0 else s * (s + 2) / (s + 1) ^ 2
private def posCutAnti (s : ℝ) : ℝ := if s ≤ 0 then 0 else s ^ 2 / 2 - s + Real.log (s + 1)

private theorem posCut_nonneg (s : ℝ) : 0 ≤ posCut s := by
  unfold posCut; split_ifs with h
  · rfl
  · push Not at h; positivity

private theorem posCut_le_max (s : ℝ) : posCut s ≤ max s 0 := by
  unfold posCut; split_ifs with h
  · exact le_max_right _ _
  · push Not at h; exact le_trans ((div_le_iff₀ (by linarith)).2 (by nlinarith)) (le_max_left s 0)

private theorem posCutDeriv_bounds (s : ℝ) : 0 ≤ posCutDeriv s ∧ posCutDeriv s ≤ 1 := by
  unfold posCutDeriv; split_ifs with h
  · norm_num
  · push Not at h; exact ⟨by positivity, (div_le_one (by positivity)).2 (by nlinarith)⟩

private theorem continuous_posCutDeriv : Continuous posCutDeriv :=
  continuous_iff_continuousAt.2 fun s => by
    rcases lt_trichotomy s 0 with hs | rfl | hs
    · exact (continuousAt_const (y := (0 : ℝ))).congr
        (by filter_upwards [Iio_mem_nhds hs] with t ht; simp [posCutDeriv, ht.le])
    · rw [Metric.continuousAt_iff]; intro ε hε
      refine ⟨min 1 (ε / 3), by positivity, fun t ht => ?_⟩
      rw [Real.dist_eq] at ht ⊢; simp only [sub_zero, posCutDeriv, le_refl, ↓reduceIte] at ht ⊢
      split_ifs with h
      · simpa using hε
      · push Not at h
        have ht1 := lt_of_lt_of_le (by rwa [abs_of_pos h] at ht) (min_le_left _ _)
        have ht2 := lt_of_lt_of_le (by rwa [abs_of_pos h] at ht) (min_le_right _ _)
        have h1 : |t * (t + 2) / (t + 1) ^ 2| ≤ 3 * t := by
          rw [abs_of_nonneg (by positivity), div_le_iff₀ (by positivity)]; nlinarith [sq_nonneg t]
        linarith
    · exact (show ContinuousAt (fun t : ℝ => t * (t + 2) / (t + 1) ^ 2) s by fun_prop (disch := positivity)).congr
        (by filter_upwards [Ioi_mem_nhds hs] with t ht; simp [posCutDeriv, not_le.2 ht])

private theorem hasDerivAt_posCut (s : ℝ) : HasDerivAt posCut (posCutDeriv s) s := by
  rcases lt_trichotomy s 0 with hs | rfl | hs
  · rw [show posCutDeriv s = 0 by simp [posCutDeriv, hs.le]]
    exact (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq
      (by filter_upwards [Iio_mem_nhds hs] with t ht; simp [posCut, ht.le])
  · rw [hasDerivAt_iff_tendsto_slope_zero]; simp only [posCut, posCutDeriv, le_refl, ↓reduceIte, zero_add, sub_zero]
    rw [Metric.tendsto_nhdsWithin_nhds]; intro ε hε
    refine ⟨ε, hε, fun t _ ht => ?_⟩
    rw [Real.dist_eq, sub_zero] at ht ⊢; simp only [smul_eq_mul]; split_ifs with h
    · simpa using hε
    · push Not at h
      rw [show t⁻¹ * (t ^ 2 / (t + 1)) = t / (t + 1) by field_simp, abs_of_nonneg (by positivity)]
      rw [abs_of_pos h] at ht; linarith [(div_le_iff₀ (by linarith)).2 (by nlinarith : t ≤ t * (t + 1))]
  · have h0 := ((by simpa using hasDerivAt_pow 2 s : HasDerivAt (fun t : ℝ => t ^ 2) (2 * s) s).div
      ((hasDerivAt_id' s).add_const 1) (by linarith))
    rw [show (2 * s * (s + 1) - s ^ 2 * 1) / (s + 1) ^ 2 = posCutDeriv s by simp [posCutDeriv, not_le.2 hs]; ring] at h0
    exact h0.congr_of_eventuallyEq (by filter_upwards [Ioi_mem_nhds hs] with t ht; simp [posCut, not_le.2 ht])

private theorem contDiff_posCut : ContDiff ℝ 1 posCut :=
  contDiff_one_iff_deriv.2 ⟨fun s => (hasDerivAt_posCut s).differentiableAt, by
    simpa [funext fun s => (hasDerivAt_posCut s).deriv] using continuous_posCutDeriv⟩

private theorem abs_posCut_sub_le (a b : ℝ) : |posCut a - posCut b| ≤ |a - b| := by
  simpa [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_deriv_le (f := posCut) (C := 1)
    (fun x _ => (hasDerivAt_posCut x).differentiableAt)
    (fun x _ => by rw [(hasDerivAt_posCut x).deriv, Real.norm_eq_abs, abs_of_nonneg (posCutDeriv_bounds x).1]; exact (posCutDeriv_bounds x).2)
    convex_univ (mem_univ b) (mem_univ a)

private theorem posCut_mono : Monotone posCut :=
  monotone_of_deriv_nonneg (fun s => (hasDerivAt_posCut s).differentiableAt)
    (fun s => by rw [(hasDerivAt_posCut s).deriv]; exact (posCutDeriv_bounds s).1)

private theorem hasDerivAt_posCutAnti_pos {s : ℝ} (hs : 0 < s) :
    HasDerivAt (fun t : ℝ => t ^ 2 / 2 - t + Real.log (t + 1)) (posCut s) s := by
  have h1 : HasDerivAt (fun t : ℝ => t ^ 2 / 2) s s := by convert (hasDerivAt_pow 2 s).div_const 2 using 1; ring
  convert (h1.fun_sub (hasDerivAt_id' s)).fun_add (((hasDerivAt_id' s).add_const 1).log (by linarith)) using 1
  simp only [posCut, not_le.2 hs, ↓reduceIte]; field_simp; ring

private theorem hasDerivAt_posCutAnti (s : ℝ) : HasDerivAt posCutAnti (posCut s) s := by
  rcases lt_trichotomy s 0 with hs | rfl | hs
  · rw [show posCut s = 0 by simp [posCut, hs.le]]
    exact (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq
      (by filter_upwards [Iio_mem_nhds hs] with t ht; simp [posCutAnti, ht.le])
  · rw [hasDerivAt_iff_tendsto_slope_zero]; simp only [posCutAnti, posCut, le_refl, ↓reduceIte, zero_add, sub_zero]
    rw [Metric.tendsto_nhdsWithin_nhds]; intro ε hε
    refine ⟨min 1 (2 * ε), by positivity, fun t _ ht => ?_⟩
    rw [Real.dist_eq, sub_zero] at ht ⊢; simp only [smul_eq_mul]; split_ifs with h
    · simpa using hε
    · push Not at h
      have hnn : 0 ≤ t ^ 2 / 2 - t + Real.log (t + 1) := by
        simpa using monotoneOn_of_deriv_nonneg (convex_Ici 0)
          (fun x hx => ContinuousAt.continuousWithinAt (by have : 0 ≤ x := hx; fun_prop (disch := linarith)))
          (fun x hx => (hasDerivAt_posCutAnti_pos (by simpa using hx)).differentiableAt.differentiableWithinAt)
          (fun x hx => by rw [(hasDerivAt_posCutAnti_pos (by simpa using hx)).deriv]; exact posCut_nonneg x)
          self_mem_Ici h.le h.le
      rw [abs_of_nonneg (mul_nonneg (inv_nonneg.2 h.le) hnn)]
      have hle : t ^ 2 / 2 - t + Real.log (t + 1) ≤ t ^ 2 / 2 := by
        linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < t + 1)]
      have hdiv : t⁻¹ * (t ^ 2 / 2 - t + Real.log (t + 1)) ≤ t / 2 :=
        (mul_le_mul_of_nonneg_left hle (inv_nonneg.2 h.le)).trans_eq (by field_simp)
      rw [abs_of_pos h] at ht; linarith [lt_of_lt_of_le ht (min_le_right _ _)]
  · exact (hasDerivAt_posCutAnti_pos hs).congr_of_eventuallyEq
      (by filter_upwards [Ioi_mem_nhds hs] with t ht; simp [posCutAnti, not_le.2 ht])

private theorem posCutAnti_nonneg (s : ℝ) : 0 ≤ posCutAnti s := by
  have hmono := monotone_of_deriv_nonneg (fun x => (hasDerivAt_posCutAnti x).differentiableAt)
    (fun x => by rw [(hasDerivAt_posCutAnti x).deriv]; exact posCut_nonneg x)
  rcases le_total s 0 with hs | hs
  · simp [posCutAnti, hs]
  · simpa [posCutAnti] using hmono hs

private theorem posCutAnti_le_half_sq (s : ℝ) : posCutAnti s ≤ s ^ 2 / 2 := by
  rcases le_total s 0 with hs | hs
  · simp [posCutAnti, hs]; positivity
  · have hmono : MonotoneOn (fun t => t ^ 2 / 2 - posCutAnti t) (Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun x _ => ((continuous_pow 2 |>.div_const 2).continuousAt.sub (hasDerivAt_posCutAnti x).continuousAt).continuousWithinAt)
        (fun x _ => (((hasDerivAt_pow 2 x).div_const 2).differentiableAt.sub (hasDerivAt_posCutAnti x).differentiableAt).differentiableWithinAt)
        (fun x hx => by
          have hd : HasDerivAt (fun t => t ^ 2 / 2 - posCutAnti t) (x - posCut x) x := by
            convert ((hasDerivAt_pow 2 x).div_const 2).fun_sub (hasDerivAt_posCutAnti x) using 1; ring
          rw [hd.deriv]; linarith [posCut_le_max x, max_eq_left (interior_subset hx)])
    have h0 := hmono self_mem_Ici hs hs
    have : (0 : ℝ) ^ 2 / 2 - posCutAnti 0 = 0 := by simp [posCutAnti]
    linarith

private theorem posCutAnti_sub_le (a b : ℝ) : posCutAnti b - posCutAnti a ≤ posCut b * (b - a) := by
  rcases lt_trichotomy a b with hab | rfl | hba
  · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope posCutAnti posCut hab
      (fun x _ => (hasDerivAt_posCutAnti x).continuousAt.continuousWithinAt) (fun x _ => hasDerivAt_posCutAnti x)
    rw [show posCutAnti b - posCutAnti a = posCut c * (b - a) by rw [hslope, div_mul_cancel₀ _ (sub_ne_zero.2 hab.ne')]]
    exact mul_le_mul_of_nonneg_right (posCut_mono hc.2.le) (sub_nonneg.2 hab.le)
  · simp
  · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope posCutAnti posCut hba
      (fun x _ => (hasDerivAt_posCutAnti x).continuousAt.continuousWithinAt) (fun x _ => hasDerivAt_posCutAnti x)
    have hmul : posCutAnti a - posCutAnti b = posCut c * (a - b) := by rw [hslope, div_mul_cancel₀ _ (sub_ne_zero.2 hba.ne')]
    linarith [mul_le_mul_of_nonneg_right (posCut_mono hc.1.le) (sub_nonneg.2 hba.le)]

private theorem posCut_sq_le_three_mul (s : ℝ) : posCut s ^ 2 ≤ 3 * posCutAnti s * posCutDeriv s := by
  rcases le_or_gt s 0 with hs | hs
  · simp [posCut, posCutDeriv, posCutAnti, hs]
  · have hcube : s ^ 3 / (3 * (s + 1)) ≤ posCutAnti s := by
      have hmono : MonotoneOn (fun t => posCutAnti t - t ^ 3 / (3 * (t + 1))) (Ici 0) :=
        monotoneOn_of_deriv_nonneg (convex_Ici 0)
          (fun x hx => ((hasDerivAt_posCutAnti x).continuousAt.sub (by have : 0 ≤ x := hx; fun_prop (disch := linarith))).continuousWithinAt)
          (fun x hx => ((hasDerivAt_posCutAnti x).differentiableAt.sub
            ((hasDerivAt_pow 3 x).div (((hasDerivAt_id' x).add_const 1).const_mul 3)
              (by have : 0 < x := (by simpa using hx); positivity)).differentiableAt).differentiableWithinAt)
          (fun x hx => by
            have hx' : 0 < x := by simpa using hx
            have hd : HasDerivAt (fun t => posCutAnti t - t ^ 3 / (3 * (t + 1)))
                (posCut x - (3 * x ^ 2 * (3 * (x + 1)) - x ^ 3 * 3) / (3 * (x + 1)) ^ 2) x :=
              (hasDerivAt_posCutAnti x).fun_sub
                ((by simpa using hasDerivAt_pow 3 x : HasDerivAt (fun t : ℝ => t ^ 3) (3 * x ^ 2) x).div
                  (by simpa using ((hasDerivAt_id' x).add_const 1).const_mul 3 : HasDerivAt (fun t : ℝ => 3 * (t + 1)) 3 x) (by positivity))
            rw [hd.deriv]; simp only [posCut, not_le.2 hx', ↓reduceIte]
            rw [show x ^ 2 / (x + 1) - (3 * x ^ 2 * (3 * (x + 1)) - x ^ 3 * 3) / (3 * (x + 1)) ^ 2 = x ^ 3 / (3 * (x + 1) ^ 2) by field_simp; ring]
            positivity)
      have h0 := hmono self_mem_Ici hs.le hs.le
      have : posCutAnti 0 - (0 : ℝ) ^ 3 / (3 * (0 + 1)) = 0 := by simp [posCutAnti]
      linarith
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcube (by norm_num : (0 : ℝ) ≤ 3)) (posCutDeriv_bounds s).1)
    simp only [posCut, posCutDeriv, not_le.2 hs, ↓reduceIte]
    rw [div_pow, show 3 * (s ^ 3 / (3 * (s + 1))) * (s * (s + 2) / (s + 1) ^ 2) = s ^ 4 * (s + 2) / (s + 1) ^ 3 by field_simp,
      div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith

private theorem posCutAnti_pos_of_pos {s : ℝ} (hs : 0 < s) : 0 < posCutAnti s := by
  have h := posCut_sq_le_three_mul s
  have hp : 0 < posCut s := by simp [posCut, not_le.2 hs]; positivity
  by_contra hle; push Not at hle
  rw [le_antisymm hle (posCutAnti_nonneg s)] at h; nlinarith

/-! ## Part 2: Elementary `H₀¹(Ω)` as the closure of `C_c¹(Ω)` in `L²(Ω) × L²(Ω; ℝᵈ)` -/

private abbrev volumeOn {d : ℕ} (Ω : Set (Vec d)) : Measure (Vec d) := volume.restrict Ω
private abbrev RScal {d : ℕ} (Ω : Set (Vec d)) := Lp ℝ 2 (volumeOn Ω)
private abbrev RVec {d : ℕ} (Ω : Set (Vec d)) := Lp (EuclideanSpace ℝ (Fin d)) 2 (volumeOn Ω)
private abbrev RAmb {d : ℕ} (Ω : Set (Vec d)) := WithLp 2 (RScal Ω × RVec Ω)

private def IsCc1 {d : ℕ} (Ω : Set (Vec d)) (φ : Vec d → ℝ) : Prop :=
  ContDiff ℝ 1 φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ Ω

private theorem isFiniteMeasure_volumeOn {d : ℕ} {Ω : Set (Vec d)} (hΩb : Bornology.IsBounded Ω) :
    IsFiniteMeasure (volumeOn Ω) :=
  ⟨by rw [volumeOn, Measure.restrict_apply_univ]; exact hΩb.measure_lt_top⟩

private lemma cont_toLp_grad {d : ℕ} {φ : Vec d → ℝ} (hφ : ContDiff ℝ 1 φ) :
    Continuous (fun y => WithLp.toLp 2 (classicalGradient φ y)) :=
  (PiLp.continuous_toLp 2 (fun _ : Fin d => ℝ)).comp (continuous_pi fun _ =>
    (hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const)

private def cc1Embed {d : ℕ} {Ω : Set (Vec d)} (φ : Vec d → ℝ) (hφ : IsCc1 Ω φ) : RAmb Ω :=
  WithLp.toLp 2
    ((hφ.1.continuous.memLp_of_hasCompactSupport (μ := volumeOn Ω) hφ.2.1).toLp φ,
     ((cont_toLp_grad hφ.1).memLp_of_hasCompactSupport (μ := volumeOn Ω)
       (HasCompactSupport.of_support_subset_isCompact hφ.2.1.isCompact fun y hy => by
         by_contra hnot; apply hy; ext i
         exact image_eq_zero_of_notMem_tsupport (f := fun w => fderiv ℝ φ w (basisVec i))
           fun h => hnot (tsupport_fderiv_apply_subset ℝ (basisVec i) h))).toLp _)

private theorem cc1Embed_fst {d : ℕ} {Ω : Set (Vec d)} (φ : Vec d → ℝ) (hφ : IsCc1 Ω φ) :
    ((WithLp.ofLp (cc1Embed φ hφ)).1 : Vec d → ℝ) =ᵐ[volumeOn Ω] φ := by
  unfold cc1Embed; dsimp only; exact MemLp.coeFn_toLp _

private theorem cc1Embed_snd {d : ℕ} {Ω : Set (Vec d)} (φ : Vec d → ℝ) (hφ : IsCc1 Ω φ) :
    ((WithLp.ofLp (cc1Embed φ hφ)).2 : Vec d → EuclideanSpace ℝ (Fin d)) =ᵐ[volumeOn Ω]
      fun y => WithLp.toLp 2 (classicalGradient φ y) := by
  unfold cc1Embed; dsimp only; exact MemLp.coeFn_toLp _

private def h01Core {d : ℕ} (Ω : Set (Vec d)) : Submodule ℝ (RAmb Ω) where
  carrier := {p | ∃ φ, ∃ hφ : IsCc1 Ω φ, p = cc1Embed φ hφ}
  zero_mem' := by
    have h0 : IsCc1 Ω (fun _ => 0) := ⟨contDiff_const, HasCompactSupport.zero, by simp⟩
    refine ⟨fun _ => 0, h0, ?_⟩
    apply WithLp.ofLp_injective; apply Prod.ext
    · exact Lp.ext ((Lp.coeFn_zero ℝ 2 (volumeOn Ω)).trans (cc1Embed_fst _ h0).symm)
    · refine Lp.ext ((Lp.coeFn_zero (EuclideanSpace ℝ (Fin d)) 2 (volumeOn Ω)).trans ?_)
      filter_upwards [cc1Embed_snd _ h0] with y hy
      rw [hy]; ext i; simp [classicalGradient]
  add_mem' := by
    rintro _ _ ⟨φ, hφ, rfl⟩ ⟨ψ, hψ, rfl⟩
    have hadd : IsCc1 Ω (φ + ψ) :=
      ⟨hφ.1.add hψ.1, hφ.2.1.add hψ.2.1, (tsupport_add φ ψ).trans (union_subset hφ.2.2 hψ.2.2)⟩
    refine ⟨φ + ψ, hadd, ?_⟩
    apply WithLp.ofLp_injective; apply Prod.ext
    · refine Lp.ext ?_
      filter_upwards [Lp.coeFn_add (WithLp.ofLp (cc1Embed φ hφ)).1 (WithLp.ofLp (cc1Embed ψ hψ)).1,
        cc1Embed_fst φ hφ, cc1Embed_fst ψ hψ, cc1Embed_fst (φ + ψ) hadd] with y ha h1 h2 h3
      rw [WithLp.ofLp_add, Prod.fst_add, ha, Pi.add_apply, h1, h2, h3]; rfl
    · refine Lp.ext ?_
      filter_upwards [Lp.coeFn_add (WithLp.ofLp (cc1Embed φ hφ)).2 (WithLp.ofLp (cc1Embed ψ hψ)).2,
        cc1Embed_snd φ hφ, cc1Embed_snd ψ hψ, cc1Embed_snd (φ + ψ) hadd] with y ha h1 h2 h3
      rw [WithLp.ofLp_add, Prod.snd_add, ha, Pi.add_apply, h1, h2, h3]; ext i
      have hd1 := hφ.1.differentiable one_ne_zero y
      have hd2 := hψ.1.differentiable one_ne_zero y
      simp [classicalGradient, fderiv_add hd1 hd2]
  smul_mem' := by
    rintro c _ ⟨φ, hφ, rfl⟩
    have hsmul : IsCc1 Ω (c • φ) :=
      ⟨contDiff_const.smul hφ.1, hφ.2.1.smul_left,
        (tsupport_smul_subset_right (fun _ => c) φ).trans hφ.2.2⟩
    refine ⟨c • φ, hsmul, ?_⟩
    apply WithLp.ofLp_injective; apply Prod.ext
    · refine Lp.ext ?_
      filter_upwards [Lp.coeFn_smul c (WithLp.ofLp (cc1Embed φ hφ)).1,
        cc1Embed_fst φ hφ, cc1Embed_fst (c • φ) hsmul] with y hs h1 h2
      rw [WithLp.ofLp_smul, Prod.smul_fst, hs, Pi.smul_apply, h1, h2]; rfl
    · refine Lp.ext ?_
      filter_upwards [Lp.coeFn_smul c (WithLp.ofLp (cc1Embed φ hφ)).2,
        cc1Embed_snd φ hφ, cc1Embed_snd (c • φ) hsmul] with y hs h1 h2
      rw [WithLp.ofLp_smul, Prod.smul_snd, hs, Pi.smul_apply, h1, h2]; ext i
      have hd := hφ.1.differentiable one_ne_zero y
      simp [classicalGradient, fderiv_const_smul hd]

private abbrev H01 {d : ℕ} (Ω : Set (Vec d)) := ↥(h01Core Ω).topologicalClosure

private instance {d : ℕ} (Ω : Set (Vec d)) : CompleteSpace (H01 Ω) :=
  (h01Core Ω).isClosed_topologicalClosure.completeSpace_coe

private abbrev h01Val {d : ℕ} {Ω : Set (Vec d)} (u : H01 Ω) : RScal Ω := (WithLp.ofLp u.1).1
private abbrev h01Grad {d : ℕ} {Ω : Set (Vec d)} (u : H01 Ω) : RVec Ω := (WithLp.ofLp u.1).2

private theorem exists_cc1_tendsto {d : ℕ} {Ω : Set (Vec d)} (u : H01 Ω) :
    ∃ (φ : ℕ → Vec d → ℝ) (hφ : ∀ n, IsCc1 Ω (φ n)),
      Tendsto (fun n => cc1Embed (φ n) (hφ n)) atTop (𝓝 u.1) := by
  have hm : u.1 ∈ closure ((h01Core Ω : Set (RAmb Ω))) := u.2
  rw [mem_closure_iff_seq_limit] at hm
  obtain ⟨seq, hmem, htend⟩ := hm
  choose φ hφ heq using hmem
  exact ⟨φ, hφ, htend.congr fun n => heq n⟩

/-! ## Part 3: Integration by parts, `posCut` composition, and smooth barriers in `H₀¹(Ω)` -/

private theorem tendsto_eLpNorm_two_zero_of_dominated {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] {f : ℕ → α → E} {g : α → ℝ}
    (hf : ∀ n, AEStronglyMeasurable (f n) μ) (hg : MemLp g 2 μ)
    (hbound : ∀ n, ∀ᵐ y ∂μ, ‖f n y‖ ≤ g y)
    (hlim : ∀ᵐ y ∂μ, Tendsto (fun n => f n y) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (f n) 2 μ) atTop (𝓝 0) := by
  have hnorm_lim : Tendsto (fun n => ∫ y, ‖f n y‖ ^ 2 ∂μ) atTop (𝓝 0) := by
    have h0 := tendsto_integral_of_dominated_convergence (fun y => g y ^ 2)
      (fun n => (hf n).norm.pow 2) (by simpa [sq] using hg.integrable_sq)
      (fun n => (hbound n).mono fun _ hy => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact pow_le_pow_left₀ (norm_nonneg _) hy 2)
      (hlim.mono fun _ hy => by simpa using hy.norm.pow 2)
    simpa using h0
  have heq : ∀ n, eLpNorm (f n) 2 μ = ENNReal.ofReal (Real.sqrt (∫ y, ‖f n y‖ ^ 2 ∂μ)) := fun n => by
    rw [eLpNorm_eq_eLpNorm' (by norm_num) (by norm_num) (hf n), eLpNorm'_eq_lintegral_enorm,
      show (∫⁻ y, ‖f n y‖ₑ ^ (2 : ℝ≥0∞).toReal ∂μ) = ENNReal.ofReal (∫ y, ‖f n y‖ ^ 2 ∂μ) by
        rw [ofReal_integral_eq_lintegral_ofReal (hg.mono' (hf n) (hbound n)).norm.integrable_sq (Eventually.of_forall fun _ => sq_nonneg _)]
        exact lintegral_congr fun _ => by rw [ENNReal.toReal_ofNat, ENNReal.rpow_two, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm],
      ENNReal.toReal_ofNat, Real.sqrt_eq_rpow, ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun _ => sq_nonneg _) (by norm_num)]
  simp_rw [heq]
  simpa only [Function.comp_def, Real.sqrt_zero, ENNReal.ofReal_zero] using
    (ENNReal.continuous_ofReal.comp Real.continuous_sqrt).tendsto 0 |>.comp hnorm_lim

private theorem integral_fderiv_eq_zero_of_cc1 {d : ℕ} (f : Vec d → ℝ)
    (hf : ContDiff ℝ 1 f) (hfc : HasCompactSupport f) (i : Fin d) :
    ∫ y : Vec d, fderiv ℝ f y (basisVec i) = 0 := by
  simpa using integral_mul_fderiv_coord_eq_neg isOpen_univ i (f := fun _ => (1 : ℝ)) (df := fun _ => 0)
    continuousOn_const continuousOn_const hf hfc (Set.subset_univ _) fun _ _ => hasDerivAt_const _ _

private theorem ibp_H01 {d : ℕ} {Ω : Set (Vec d)} (u : H01 Ω) (ψ : Vec d → ℝ) (hψ : IsCc1 Ω ψ) (i : Fin d) :
    ∫ y, (h01Grad u y).ofLp i * ψ y ∂(volumeOn Ω) = - ∫ y, h01Val u y * classicalGradient ψ y i ∂(volumeOn Ω) := by
  have hψ_grad_cont : Continuous (fun y => classicalGradient ψ y i) :=
    (hψ.1.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have he_mem : MemLp (fun y => WithLp.toLp 2 (fun k : Fin d => if k = i then ψ y else 0)) 2 (volumeOn Ω) :=
    ((PiLp.continuous_toLp 2 (fun _ : Fin d => ℝ)).comp
      (continuous_pi fun k => if hk : k = i then hψ.1.continuous.congr fun _ => by simp [hk]
        else (continuous_const (y := (0 : ℝ))).congr fun _ => by simp [hk])).memLp_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact hψ.2.1.isCompact fun y hy => by
        by_contra hnot; apply hy; ext k
        by_cases hk : k = i
        · subst hk; simp [image_eq_zero_of_notMem_tsupport hnot]
        · simp [hk])
  have hd_mem : MemLp (fun y => classicalGradient ψ y i) 2 (volumeOn Ω) :=
    hψ_grad_cont.memLp_of_hasCompactSupport (hψ.2.1.fderiv_apply (𝕜 := ℝ) (basisVec i))
  let e_ψ : RVec Ω := he_mem.toLp _
  let d_ψ : RScal Ω := hd_mem.toLp _
  have hinnerL : ∀ p : RAmb Ω, inner ℝ (WithLp.ofLp p).2 e_ψ = ∫ y, ((WithLp.ofLp p).2 y).ofLp i * ψ y ∂(volumeOn Ω) := fun p => by
    rw [L2.inner_def]; refine integral_congr_ae ?_
    filter_upwards [MemLp.coeFn_toLp he_mem] with y hy; rw [hy, EuclideanSpace.inner_eq_star_dotProduct]; simp [dotProduct, mul_comm]
  have hinnerR : ∀ p : RAmb Ω, inner ℝ (WithLp.ofLp p).1 d_ψ = ∫ y, (WithLp.ofLp p).1 y * classicalGradient ψ y i ∂(volumeOn Ω) := fun p => by
    rw [L2.inner_def]; refine integral_congr_ae ?_
    filter_upwards [MemLp.coeFn_toLp hd_mem] with y hy; rw [hy, RCLike.inner_apply, conj_trivial]; ring
  rw [← hinnerL u.1, ← hinnerR u.1]
  obtain ⟨φ, hφ, htend⟩ := exists_cc1_tendsto u
  refine tendsto_nhds_unique
    (((continuous_snd.comp (WithLp.prodContinuousLinearEquiv 2 ℝ (RScal Ω) (RVec Ω)).continuous).inner continuous_const).tendsto u.1 |>.comp htend)
    (((((continuous_fst.comp (WithLp.prodContinuousLinearEquiv 2 ℝ (RScal Ω) (RVec Ω)).continuous).inner continuous_const).neg).tendsto u.1 |>.comp htend).congr fun n => ?_)
  change -inner ℝ (WithLp.ofLp (cc1Embed (φ n) (hφ n))).1 d_ψ = inner ℝ (WithLp.ofLp (cc1Embed (φ n) (hφ n))).2 e_ψ
  rw [hinnerL, hinnerR]
  have heqL : ∫ y, ((WithLp.ofLp (cc1Embed (φ n) (hφ n))).2 y).ofLp i * ψ y ∂(volumeOn Ω) = ∫ y : Vec d, classicalGradient (φ n) y i * ψ y := by
    rw [integral_congr_ae ((cc1Embed_snd (φ n) (hφ n)).mono fun _ hy => by rw [hy]), volumeOn]
    exact setIntegral_eq_integral_of_forall_compl_eq_zero fun _ hy => by simp [image_eq_zero_of_notMem_tsupport fun h => hy (hψ.2.2 h)]
  have heqR : ∫ y, (WithLp.ofLp (cc1Embed (φ n) (hφ n))).1 y * classicalGradient ψ y i ∂(volumeOn Ω) = ∫ y : Vec d, φ n y * classicalGradient ψ y i := by
    rw [integral_congr_ae ((cc1Embed_fst (φ n) (hφ n)).mono fun _ hy => by rw [hy]), volumeOn]
    exact setIntegral_eq_integral_of_forall_compl_eq_zero fun _ hy => by simp [image_eq_zero_of_notMem_tsupport fun h => hy ((hφ n).2.2 h)]
  rw [heqL, heqR]
  have hprod0 := integral_fderiv_eq_zero_of_cc1 (fun y => φ n y * ψ y) ((hφ n).1.mul hψ.1) (hφ n).2.1.mul_right i
  rw [show (fun y => fderiv ℝ (fun w => φ n w * ψ w) y (basisVec i)) =
      fun y => classicalGradient (φ n) y i * ψ y + φ n y * classicalGradient ψ y i from funext fun y => by
        rw [fderiv_fun_mul ((hφ n).1.differentiable one_ne_zero y) (hψ.1.differentiable one_ne_zero y)]; simp [classicalGradient]; ring,
    integral_add (by exact (((hφ n).1.continuous_fderiv one_ne_zero).clm_apply (continuous_const (y := basisVec i)) |>.mul hψ.1.continuous).integrable_of_hasCompactSupport hψ.2.1.mul_left)
      (by exact ((hφ n).1.continuous.mul hψ_grad_cont).integrable_of_hasCompactSupport (hφ n).2.1.mul_right)] at hprod0
  linarith

private theorem mem_H01_posCut_sub {d : ℕ} {Ω : Set (Vec d)} (hΩb : Bornology.IsBounded Ω)
    (u : H01 Ω) {M : ℝ} (hM : 0 ≤ M) :
    ∃ v : H01 Ω,
      (h01Val v : Vec d → ℝ) =ᵐ[volumeOn Ω] (fun y => posCut (h01Val u y - M)) ∧
      (h01Grad v : Vec d → EuclideanSpace ℝ (Fin d)) =ᵐ[volumeOn Ω]
        (fun y => posCutDeriv (h01Val u y - M) • h01Grad u y) := by
  have : IsFiniteMeasure (volumeOn Ω) := isFiniteMeasure_volumeOn hΩb
  obtain ⟨φ, hφ, htend⟩ := exists_cc1_tendsto u
  have htend1 : Tendsto (fun n => (WithLp.ofLp (cc1Embed (φ n) (hφ n))).1) atTop (𝓝 (h01Val u)) :=
    (continuous_fst.comp (WithLp.prodContinuousLinearEquiv 2 ℝ (RScal Ω) (RVec Ω)).continuous).tendsto u.1 |>.comp htend
  have htend2 : Tendsto (fun n => (WithLp.ofLp (cc1Embed (φ n) (hφ n))).2) atTop (𝓝 (h01Grad u)) :=
    (continuous_snd.comp (WithLp.prodContinuousLinearEquiv 2 ℝ (RScal Ω) (RVec Ω)).continuous).tendsto u.1 |>.comp htend
  have hmeas : TendstoInMeasure (volumeOn Ω) (fun n => (φ n : Vec d → ℝ)) atTop (h01Val u) :=
    tendstoInMeasure_of_tendsto_eLpNorm (p := 2) (by norm_num)
      (((Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).1 htend1).congr fun n => eLpNorm_congr_ae
        ((cc1Embed_fst (φ n) (hφ n)).mono fun y hy => by change (WithLp.ofLp (cc1Embed (φ n) (hφ n))).1 y - h01Val u y = φ n y - h01Val u y; rw [hy]))
  obtain ⟨ns, hns_mono, hae⟩ := hmeas.exists_seq_tendsto_ae
  let ψ : ℕ → Vec d → ℝ := fun k y => posCut (φ (ns k) y - M)
  have hnegM : posCut (-M) = 0 := by simp [posCut, neg_nonpos.2 hM]
  have hψ : ∀ k, IsCc1 Ω (ψ k) := fun k =>
    ⟨contDiff_posCut.comp ((hφ (ns k)).1.sub contDiff_const),
     HasCompactSupport.of_support_subset_isCompact (hφ (ns k)).2.1.isCompact fun _ hy =>
       by_contra fun hnot => hy (by simp [ψ, image_eq_zero_of_notMem_tsupport hnot, hnegM]),
     (closure_minimal (fun _ (hy : ψ k _ ≠ 0) => subset_tsupport (φ (ns k)) fun h0 => hy (by simp [ψ, h0, hnegM])) (isClosed_tsupport (φ (ns k)))).trans (hφ (ns k)).2.2⟩
  have hval_mem : MemLp (fun y => posCut (h01Val u y - M)) 2 (volumeOn Ω) :=
    MemLp.mono' (Lp.memLp (h01Val u)).norm
      (contDiff_posCut.continuous.comp_aestronglyMeasurable ((Lp.aestronglyMeasurable _).sub aestronglyMeasurable_const))
      (Eventually.of_forall fun y => by
        rw [Real.norm_eq_abs, abs_of_nonneg (posCut_nonneg _), Real.norm_eq_abs]
        simpa [hnegM, abs_of_nonneg (posCut_nonneg _), sub_neg_eq_add] using abs_posCut_sub_le (h01Val u y - M) (-M))
  have hgrad_mem : MemLp (fun y => posCutDeriv (h01Val u y - M) • h01Grad u y) 2 (volumeOn Ω) :=
    MemLp.mono' (Lp.memLp (h01Grad u)).norm
      ((continuous_posCutDeriv.comp_aestronglyMeasurable ((Lp.aestronglyMeasurable _).sub aestronglyMeasurable_const)).smul (Lp.aestronglyMeasurable _))
      (Eventually.of_forall fun _ => by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (posCutDeriv_bounds _).1]; exact mul_le_of_le_one_left (norm_nonneg _) (posCutDeriv_bounds _).2)
  let vAmb := WithLp.toLp 2 (hval_mem.toLp _, hgrad_mem.toLp _)
  have hlim1 : Tendsto (fun k => (WithLp.ofLp (cc1Embed (ψ k) (hψ k))).1) atTop (𝓝 (WithLp.ofLp vAmb).1) := by
    rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
    have h1' : Tendsto (fun k => eLpNorm (fun y => φ (ns k) y - h01Val u y) 2 (volumeOn Ω)) atTop (𝓝 0) :=
      (((Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).1 htend1).comp hns_mono.tendsto_atTop).congr fun k =>
        eLpNorm_congr_ae ((cc1Embed_fst (φ (ns k)) (hφ (ns k))).mono fun y hy => by
          change (WithLp.ofLp (cc1Embed (φ (ns k)) (hφ (ns k)))).1 y - h01Val u y = φ (ns k) y - h01Val u y; rw [hy])
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1' (fun _ => bot_le) fun k => ?_
    rw [eLpNorm_congr_ae (by filter_upwards [cc1Embed_fst (ψ k) (hψ k), MemLp.coeFn_toLp hval_mem] with y h1 h2; change (WithLp.ofLp (cc1Embed (ψ k) (hψ k))).1 y - (WithLp.ofLp vAmb).1 y = _; rw [h1, h2])]
    exact eLpNorm_mono ((hψ k).1.continuous.aestronglyMeasurable.sub (contDiff_posCut.continuous.comp_aestronglyMeasurable ((Lp.aestronglyMeasurable _).sub aestronglyMeasurable_const)))
      fun y => by simpa [Real.norm_eq_abs, sub_sub_sub_cancel_right] using abs_posCut_sub_le (φ (ns k) y - M) (h01Val u y - M)
  have hlim2 : Tendsto (fun k => (WithLp.ofLp (cc1Embed (ψ k) (hψ k))).2) atTop (𝓝 (WithLp.ofLp vAmb).2) := by
    rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
    have hgrad_ψ : ∀ k y, classicalGradient (ψ k) y = posCutDeriv (φ (ns k) y - M) • classicalGradient (φ (ns k)) y := fun k y => by
      ext i; have hcomp := (hasDerivAt_posCut (φ (ns k) y - M)).comp_hasFDerivAt y (((hφ (ns k)).1.differentiable one_ne_zero y).hasFDerivAt.fun_sub (hasFDerivAt_const M y))
      change (fderiv ℝ (posCut ∘ fun w => φ (ns k) w - M) y) (basisVec i) = _; simpa [classicalGradient] using congrArg (fun L => L (basisVec i)) hcomp.fderiv
    have hA : Tendsto (fun k => eLpNorm (fun y => posCutDeriv (φ (ns k) y - M) • (WithLp.toLp 2 (classicalGradient (φ (ns k)) y) - h01Grad u y)) 2 (volumeOn Ω)) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        ((((Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).1 htend2).comp hns_mono.tendsto_atTop).congr fun k =>
          eLpNorm_congr_ae ((cc1Embed_snd (φ (ns k)) (hφ (ns k))).mono fun y hy => by
            change (WithLp.ofLp (cc1Embed (φ (ns k)) (hφ (ns k)))).2 y - h01Grad u y = _; rw [hy]))
        (fun _ => bot_le) fun k => eLpNorm_mono
          ((continuous_posCutDeriv.comp_aestronglyMeasurable ((hφ (ns k)).1.continuous.aestronglyMeasurable.sub aestronglyMeasurable_const)).smul
            ((cont_toLp_grad (hφ (ns k)).1).aestronglyMeasurable.sub (Lp.aestronglyMeasurable _)))
          fun _ => by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (posCutDeriv_bounds _).1]; exact mul_le_of_le_one_left (norm_nonneg _) (posCutDeriv_bounds _).2
    have hB : Tendsto (fun k => eLpNorm (fun y => (posCutDeriv (φ (ns k) y - M) - posCutDeriv (h01Val u y - M)) • h01Grad u y) 2 (volumeOn Ω)) atTop (𝓝 0) :=
      tendsto_eLpNorm_two_zero_of_dominated
        (fun k => ((continuous_posCutDeriv.comp_aestronglyMeasurable ((hφ (ns k)).1.continuous.aestronglyMeasurable.sub aestronglyMeasurable_const)).sub
          (continuous_posCutDeriv.comp_aestronglyMeasurable ((Lp.aestronglyMeasurable _).sub aestronglyMeasurable_const))).smul (Lp.aestronglyMeasurable _))
        ((Lp.memLp (h01Grad u)).norm.const_mul 2)
        (fun k => Eventually.of_forall fun y => by
          rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_right (abs_le.2 ⟨by linarith [(posCutDeriv_bounds (φ (ns k) y - M)).1, (posCutDeriv_bounds (h01Val u y - M)).2],
            by linarith [(posCutDeriv_bounds (φ (ns k) y - M)).2, (posCutDeriv_bounds (h01Val u y - M)).1]⟩) (norm_nonneg _))
        (hae.mono fun y hy => by simpa using (((continuous_posCutDeriv.tendsto (h01Val u y - M)).comp (hy.sub_const M)).sub_const (posCutDeriv (h01Val u y - M))).smul_const (h01Grad u y))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (by simpa using hA.add hB) (fun _ => bot_le) fun k => ?_
    rw [eLpNorm_congr_ae (g := (fun y => posCutDeriv (φ (ns k) y - M) • (WithLp.toLp 2 (classicalGradient (φ (ns k)) y) - h01Grad u y)) +
        fun y => (posCutDeriv (φ (ns k) y - M) - posCutDeriv (h01Val u y - M)) • h01Grad u y) (by
      filter_upwards [cc1Embed_snd (ψ k) (hψ k), MemLp.coeFn_toLp hgrad_mem] with y h1 h2
      change (WithLp.ofLp (cc1Embed (ψ k) (hψ k))).2 y - (WithLp.ofLp vAmb).2 y = _
      rw [h1, h2, hgrad_ψ, WithLp.toLp_smul, Pi.add_apply, smul_sub, sub_smul]; abel)]
    exact eLpNorm_add_le (by norm_num)
  exact ⟨⟨vAmb, mem_closure_iff_seq_limit.2 ⟨fun k => cc1Embed (ψ k) (hψ k), fun k => ⟨ψ k, hψ k, rfl⟩,
    ((WithLp.prodContinuousLinearEquiv 2 ℝ (RScal Ω) (RVec Ω)).symm.continuous.tendsto _).comp (hlim1.prodMk_nhds hlim2)⟩⟩,
    MemLp.coeFn_toLp hval_mem, MemLp.coeFn_toLp hgrad_mem⟩

private theorem mem_H01_of_barrier {d : ℕ} {Ω : Set (Vec d)} (hΩ : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω) (q : Vec d → ℝ) (hq : ContDiff ℝ 1 q)
    (hq_pos : ∀ y ∈ Ω, 0 < q y) (hq_zero : ∀ y ∈ frontier Ω, q y = 0) :
    ∃ Q : H01 Ω,
      (h01Val Q : Vec d → ℝ) =ᵐ[volumeOn Ω] q ∧
      (h01Grad Q : Vec d → EuclideanSpace ℝ (Fin d)) =ᵐ[volumeOn Ω] (fun y => WithLp.toLp 2 (classicalGradient q y)) := by
  have : IsFiniteMeasure (volumeOn Ω) := isFiniteMeasure_volumeOn hΩb
  have hcl := hΩb.isCompact_closure
  have hgrad_cont := cont_toLp_grad hq
  obtain ⟨Cq, hCq⟩ := hcl.exists_bound_of_continuousOn hq.continuous.continuousOn
  have hq_mem : MemLp q 2 (volumeOn Ω) := MemLp.of_bound hq.continuous.aestronglyMeasurable Cq
    ((ae_restrict_mem hΩ.measurableSet).mono fun y hy => hCq y (subset_closure hy))
  obtain ⟨Cg, hCg⟩ := hcl.exists_bound_of_continuousOn hgrad_cont.continuousOn
  have hgrad_mem : MemLp (fun y => WithLp.toLp 2 (classicalGradient q y)) 2 (volumeOn Ω) :=
    MemLp.of_bound hgrad_cont.aestronglyMeasurable Cg ((ae_restrict_mem hΩ.measurableSet).mono fun y hy => hCg y (subset_closure hy))
  classical
  let ψ : ℕ → Vec d → ℝ := fun n y => if y ∈ Ω then posCut ((n + 1 : ℝ) * (q y - 1 / (n + 1 : ℝ))) / (n + 1 : ℝ) else 0
  have hK : ∀ n : ℕ, IsCompact {y ∈ closure Ω | 1 / (n + 1 : ℝ) ≤ q y} ∧ {y ∈ closure Ω | 1 / (n + 1 : ℝ) ≤ q y} ⊆ Ω := fun n =>
    ⟨hcl.of_isClosed_subset (isClosed_closure.inter (isClosed_le continuous_const hq.continuous)) fun _ hy => hy.1,
     fun y hy => by_contra fun hnot => by
       have h0 := hq_zero y (by rw [hΩ.frontier_eq]; exact ⟨hy.1, hnot⟩)
       have : (0 : ℝ) < 1 / (n + 1 : ℝ) := by positivity
       linarith [hy.2]⟩
  have hψ : ∀ n : ℕ, IsCc1 Ω (ψ n) := fun n => by
    have hsupp_sub : Function.support (ψ n) ⊆ {y ∈ closure Ω | 1 / (n + 1 : ℝ) ≤ q y} := fun y hy => by
      by_cases hyΩ : y ∈ Ω
      · refine ⟨subset_closure hyΩ, by_contra fun hlt => ?_⟩
        push Not at hlt
        have hnp : (n + 1 : ℝ) * (q y - 1 / (n + 1 : ℝ)) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
        exact hy (by simp only [ψ, hyΩ, ↓reduceIte, posCut, hnp, zero_div])
      · exact (hy (by simp [ψ, hyΩ])).elim
    have htsupp := closure_minimal hsupp_sub (hK n).1.isClosed
    refine ⟨contDiff_iff_contDiffAt.2 fun y => ?_, HasCompactSupport.of_support_subset_isCompact (hK n).1 hsupp_sub, htsupp.trans (hK n).2⟩
    by_cases hyΩ : y ∈ Ω
    · exact ((contDiff_posCut.comp ((contDiff_const (c := (n + 1 : ℝ))).mul (hq.sub (contDiff_const (c := 1 / (n + 1 : ℝ)))))).div_const (n + 1 : ℝ)).contDiffAt.congr_of_eventuallyEq
        (by filter_upwards [hΩ.mem_nhds hyΩ] with w hw; simp [ψ, hw])
    · exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
        (by filter_upwards [(hK n).1.isClosed.isOpen_compl.mem_nhds (fun h => hyΩ ((hK n).2 h))] with w hw
            exact image_eq_zero_of_notMem_tsupport fun h => hw (htsupp h))
  have hlim1 : Tendsto (fun n => (WithLp.ofLp (cc1Embed (ψ n) (hψ n))).1) atTop (𝓝 (hq_mem.toLp q)) := by
    rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
    refine (tendsto_eLpNorm_two_zero_of_dominated (f := fun n y => ψ n y - q y)
      (fun n => (hψ n).1.continuous.aestronglyMeasurable.sub hq.continuous.aestronglyMeasurable) (hq_mem.norm.const_mul 2)
      (fun n => (ae_restrict_mem hΩ.measurableSet).mono fun y hy => by
        have hle : ψ n y ≤ q y := by
          simp only [ψ, hy, ↓reduceIte]; rw [div_le_iff₀ (by positivity)]
          refine (posCut_le_max _).trans (max_le ?_ (by have := (hq_pos y hy).le; positivity))
          have : (n + 1 : ℝ) * (1 / (n + 1 : ℝ)) = 1 := by field_simp
          nlinarith
        have hqp := (hq_pos y hy).le
        have hnn : 0 ≤ ψ n y := by simp only [ψ, hy, ↓reduceIte]; exact div_nonneg (posCut_nonneg _) (by positivity)
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hqp, abs_of_nonpos (by linarith)]; linarith)
      ((ae_restrict_mem hΩ.measurableSet).mono fun y hy => by
        have hqp := hq_pos y hy
        refine squeeze_zero_norm' ?_ (by simpa using tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds) : Tendsto (fun n : ℕ => 2 / ((n : ℝ) + 1)) atTop (𝓝 0))
        obtain ⟨N, hN⟩ := exists_nat_gt (1 / q y)
        filter_upwards [eventually_ge_atTop N] with n hn
        have hn1 : 1 / (n + 1 : ℝ) < q y := (div_lt_iff₀ (by positivity)).2 <| by
          have : 1 / q y < (n : ℝ) + 1 := hN.trans (by exact_mod_cast Nat.lt_succ_of_le hn)
          rwa [div_lt_iff₀ hqp, mul_comm] at this
        let s : ℝ := (n + 1 : ℝ) * (q y - 1 / (n + 1 : ℝ))
        have hs : 0 < s := mul_pos (by positivity) (sub_pos.2 hn1)
        have hqs : q y = (s + 1) / (n + 1 : ℝ) := (eq_div_iff (by positivity)).2 (by dsimp [s]; field_simp; ring)
        have hψeq : ψ n y = s ^ 2 / ((s + 1) * (n + 1 : ℝ)) := by
          simp only [ψ, hy, ↓reduceIte, posCut, not_le.2 hs, s]; rw [div_div]
        have hsimp : q y - ψ n y = (2 * s + 1) / ((s + 1) * (n + 1 : ℝ)) := by
          rw [hψeq, hqs]
          have : (n : ℝ) + 1 ≠ 0 := by positivity
          have : s + 1 ≠ 0 := by linarith
          field_simp; ring
        have hge0 : 0 ≤ q y - ψ n y := by rw [hsimp]; positivity
        rw [Real.norm_eq_abs, abs_sub_comm, abs_of_nonneg hge0, hsimp,
          div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith)).congr fun n => eLpNorm_congr_ae (by
      filter_upwards [cc1Embed_fst (ψ n) (hψ n), MemLp.coeFn_toLp hq_mem] with y h1 h2
      change ψ n y - q y = (WithLp.ofLp (cc1Embed (ψ n) (hψ n))).1 y - (hq_mem.toLp q) y; rw [h1, h2])
  have hlim2 : Tendsto (fun n => (WithLp.ofLp (cc1Embed (ψ n) (hψ n))).2) atTop (𝓝 (hgrad_mem.toLp _)) := by
    rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
    have hgrad_ψ : ∀ n, ∀ y ∈ Ω, classicalGradient (ψ n) y = posCutDeriv ((n + 1 : ℝ) * (q y - 1 / (n + 1 : ℝ))) • classicalGradient q y := fun n y hy => by
      have hev : ψ n =ᶠ[nhds y] fun w => ((n + 1 : ℝ)⁻¹) * posCut ((n + 1 : ℝ) * (q w - 1 / (n + 1 : ℝ))) := by
        filter_upwards [hΩ.mem_nhds hy] with w hw; simp [ψ, hw, div_eq_inv_mul]
      have hcomp := ((hasDerivAt_posCut ((n + 1 : ℝ) * (q y - 1 / (n + 1 : ℝ)))).comp_hasFDerivAt y
        ((((hq.differentiable one_ne_zero y).hasFDerivAt).sub (hasFDerivAt_const _ y)).const_mul (n + 1 : ℝ))).const_mul ((n + 1 : ℝ)⁻¹)
      ext i; have hfd := congrArg (fun L => L (basisVec i)) (hev.fderiv_eq.trans hcomp.fderiv)
      have : (n : ℝ) + 1 ≠ 0 := by positivity
      simp only [classicalGradient, Pi.smul_apply, smul_eq_mul, smul_apply, sub_zero] at hfd ⊢
      rw [hfd]; field_simp
    refine (tendsto_eLpNorm_two_zero_of_dominated (f := fun n y => WithLp.toLp 2 (classicalGradient (ψ n) y) - WithLp.toLp 2 (classicalGradient q y))
      (fun n => (cont_toLp_grad (hψ n).1).aestronglyMeasurable.sub hgrad_cont.aestronglyMeasurable) (hgrad_mem.norm.const_mul 2)
      (fun n => (ae_restrict_mem hΩ.measurableSet).mono fun y hy => by
        rw [hgrad_ψ n y hy, WithLp.toLp_smul,
          show posCutDeriv ((n + 1 : ℝ) * (q y - 1 / (n + 1 : ℝ))) • WithLp.toLp 2 (classicalGradient q y) - WithLp.toLp 2 (classicalGradient q y) =
            (posCutDeriv ((n + 1 : ℝ) * (q y - 1 / (n + 1 : ℝ))) - 1) • WithLp.toLp 2 (classicalGradient q y) by rw [sub_smul, one_smul],
          norm_smul, Real.norm_eq_abs]
        have hb := posCutDeriv_bounds ((n + 1 : ℝ) * (q y - 1 / (n + 1 : ℝ)))
        exact mul_le_mul_of_nonneg_right (abs_le.2 ⟨by linarith, by linarith⟩) (norm_nonneg _))
      ((ae_restrict_mem hΩ.measurableSet).mono fun y hy => by
        have htend_s : Tendsto (fun n : ℕ => ((n : ℝ) + 1) * (q y - 1 / ((n : ℝ) + 1))) atTop atTop := by
          rw [show (fun n : ℕ => ((n : ℝ) + 1) * (q y - 1 / ((n : ℝ) + 1))) = fun n : ℕ => ((n : ℝ) + 1) * q y - 1 from funext fun _ => by field_simp]
          exact ((tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).atTop_mul_const (hq_pos y hy)).atTop_add tendsto_const_nhds
        have htend_d : Tendsto posCutDeriv atTop (𝓝 1) := by
          have hsq : Tendsto (fun s : ℝ => (s + 1) ^ 2) atTop atTop := tendsto_atTop_mono' atTop
            (by filter_upwards [Ioi_mem_atTop (0 : ℝ)] with s hs; change s + 1 ≤ (s + 1) ^ 2; nlinarith [show 0 < s from hs])
            (tendsto_id.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))
          have hsub0 : Tendsto (fun s : ℝ => 1 - 1 / (s + 1) ^ 2) atTop (𝓝 1) := by
            simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_const_nhds.div_atTop hsq)
          exact hsub0.congr' (by
            filter_upwards [Ioi_mem_atTop (0 : ℝ)] with s hs
            have : 0 < s := hs; simp only [posCutDeriv, not_le.2 this, ↓reduceIte]; field_simp; ring)
        have hzero_sc : Tendsto (fun n : ℕ => (posCutDeriv (((n : ℝ) + 1) * (q y - 1 / ((n : ℝ) + 1))) - 1) • WithLp.toLp 2 (classicalGradient q y)) atTop (𝓝 0) := by
          simpa using ((htend_d.comp htend_s).sub_const 1).smul_const (WithLp.toLp 2 (classicalGradient q y))
        exact hzero_sc.congr fun n => by rw [hgrad_ψ n y hy, WithLp.toLp_smul, sub_smul, one_smul])).congr fun n => eLpNorm_congr_ae (by
      filter_upwards [cc1Embed_snd (ψ n) (hψ n), MemLp.coeFn_toLp hgrad_mem] with y h1 h2
      change WithLp.toLp 2 (classicalGradient (ψ n) y) - WithLp.toLp 2 (classicalGradient q y) =
        (WithLp.ofLp (cc1Embed (ψ n) (hψ n))).2 y - (hgrad_mem.toLp _) y; rw [h1, h2])
  exact ⟨⟨WithLp.toLp 2 (hq_mem.toLp q, hgrad_mem.toLp _), mem_closure_iff_seq_limit.2
    ⟨fun n => cc1Embed (ψ n) (hψ n), fun n => ⟨ψ n, hψ n, rfl⟩,
      ((WithLp.prodContinuousLinearEquiv 2 ℝ (RScal Ω) (RVec Ω)).symm.continuous.tendsto _).comp (hlim1.prodMk_nhds hlim2)⟩⟩,
    MemLp.coeFn_toLp hq_mem, MemLp.coeFn_toLp hgrad_mem⟩

/-! ## Part 4: Rothe bilinear form, Lax–Milgram step, and pointwise barrier bounds -/

def divDrift {d : ℕ} (a : CoefficientField d) (b : ℝ → Vec d → Vec d)
    (t : ℝ) (y : Vec d) (j : Fin d) : ℝ :=
  (∑ i : Fin d, fderiv ℝ (fun w => a t w i j) y (basisVec i)) - b t y j

private lemma cd_a {d : ℕ} {a : CoefficientField d} (ha : IsSmoothCoefficient a) (i j : Fin d) :
    ContDiff ℝ (⊤ : ℕ∞) (fun z : TimeVelocity d => a z.1 z.2 i j) :=
  (contDiff_apply ℝ ℝ j).comp ((contDiff_apply ℝ (Fin d → ℝ) i).comp ha)

private lemma cd_a_t {d : ℕ} {a : CoefficientField d} (ha : IsSmoothCoefficient a) (t : ℝ) (i j : Fin d) :
    ContDiff ℝ (⊤ : ℕ∞) (fun w : Vec d => a t w i j) :=
  (cd_a ha i j).comp (contDiff_const.prodMk contDiff_id)

private lemma cd_b {d : ℕ} {b : ℝ → Vec d → Vec d}
    (hb : ContDiff ℝ (⊤ : ℕ∞) (fun z : TimeVelocity d => b z.1 z.2)) (j : Fin d) :
    ContDiff ℝ (⊤ : ℕ∞) (fun z : TimeVelocity d => b z.1 z.2 j) :=
  (contDiff_apply ℝ ℝ j).comp hb

private lemma cd_b_t {d : ℕ} {b : ℝ → Vec d → Vec d}
    (hb : ContDiff ℝ (⊤ : ℕ∞) (fun z : TimeVelocity d => b z.1 z.2)) (t : ℝ) (j : Fin d) :
    ContDiff ℝ (⊤ : ℕ∞) (fun w : Vec d => b t w j) :=
  (cd_b hb j).comp (contDiff_const.prodMk contDiff_id)

private theorem continuous_divDrift {d : ℕ} (a : CoefficientField d) (b : ℝ → Vec d → Vec d)
    (ha : IsSmoothCoefficient a) (hb : ContDiff ℝ (⊤ : ℕ∞) (fun z : TimeVelocity d => b z.1 z.2))
    (j : Fin d) : Continuous (fun z : TimeVelocity d => divDrift a b z.1 z.2 j) := by
  refine (continuous_finsetSum _ fun i _ => ?_).sub (cd_b hb j).continuous
  have hfd : Continuous (fun z : TimeVelocity d => fderiv ℝ (fun p : TimeVelocity d => a p.1 p.2 i j) z (0, basisVec i)) :=
    ((cd_a ha i j).continuous_fderiv (by simp)).clm_apply continuous_const
  refine hfd.congr fun z => ?_
  have h1 := congrArg (fun L => L (basisVec i))
    (((cd_a ha i j).differentiable (by simp) z).hasFDerivAt.comp z.2
      ((hasFDerivAt_const (𝕜 := ℝ) z.1 z.2).prodMk (hasFDerivAt_id (𝕜 := ℝ) z.2))).fderiv
  have h2 : ((fun p : TimeVelocity d => a p.1 p.2 i j) ∘ fun x => (z.1, id x)) = fun w => a z.1 w i j := rfl
  rw [h2] at h1; simpa using h1.symm

private def rotheBilin {d : ℕ} {Ω : Set (Vec d)} (a : CoefficientField d) (b : ℝ → Vec d → Vec d)
    (t : ℝ) (u v : H01 Ω) : ℝ :=
  ∫ y, (∑ i : Fin d, ∑ j : Fin d, a t y i j * (h01Grad u y).ofLp j * (h01Grad v y).ofLp i +
        ∑ j : Fin d, divDrift a b t y j * (h01Grad u y).ofLp j * h01Val v y) ∂(volumeOn Ω)

private lemma norm_sq_H01 {d : ℕ} {Ω : Set (Vec d)} (u : H01 Ω) :
    ‖u‖ ^ 2 = ‖h01Val u‖ ^ 2 + ‖h01Grad u‖ ^ 2 := by
  change ‖u.1‖ ^ 2 = _; rw [WithLp.prod_norm_sq_eq_of_L2]; rfl

private lemma norm_val_le {d : ℕ} {Ω : Set (Vec d)} (u : H01 Ω) : ‖h01Val u‖ ≤ ‖u‖ := by
  nlinarith [norm_sq_H01 u, norm_nonneg (h01Val u), norm_nonneg u, sq_nonneg ‖h01Grad u‖]

private lemma norm_grad_le {d : ℕ} {Ω : Set (Vec d)} (u : H01 Ω) : ‖h01Grad u‖ ≤ ‖u‖ := by
  nlinarith [norm_sq_H01 u, norm_nonneg (h01Grad u), norm_nonneg u, sq_nonneg ‖h01Val u‖]

private lemma sum_abs_le_sqrt_norm {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    ∑ i : Fin d, |x.ofLp i| ≤ Real.sqrt d * ‖x‖ := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin d)) (fun _ => (1 : ℝ)) (fun i => |x.ofLp i|)
  have hsq : ∑ i : Fin d, |x.ofLp i| ^ 2 = ‖x‖ ^ 2 := by rw [EuclideanSpace.norm_sq_eq]; simp [sq_abs]
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, hsq] at hcs
  have hnn : 0 ≤ ∑ i : Fin d, |x.ofLp i| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hr : (Real.sqrt d * ‖x‖) ^ 2 = (d : ℝ) * ‖x‖ ^ 2 := by rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
  nlinarith [sq_nonneg (∑ i : Fin d, |x.ofLp i| - Real.sqrt d * ‖x‖), mul_nonneg (Real.sqrt_nonneg d) (norm_nonneg x)]

private lemma rothe_quad_lower {d : ℕ} {lam : ℝ} {a : CoefficientField d}
    (hlo : HasLowerEllipticity lam a) (t : ℝ) (y : Vec d) (g : EuclideanSpace ℝ (Fin d)) :
    lam * ‖g‖ ^ 2 ≤ ∑ i : Fin d, ∑ j : Fin d, a t y i j * g.ofLp j * g.ofLp i := by
  have h0 := (Matrix.le_iff.mp (hlo t y)).dotProduct_mulVec_nonneg g.ofLp
  simp only [star_trivial, dotProduct, Matrix.mulVec, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul, sub_mul, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum,
    mul_ite, ite_mul, zero_mul, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, sub_nonneg] at h0
  rw [EuclideanSpace.norm_sq_eq, Finset.mul_sum]
  refine (le_of_eq (Finset.sum_congr rfl fun i _ => by rw [Real.norm_eq_abs, sq_abs]; ring)).trans
    (h0.trans (le_of_eq (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring)))

private lemma abs_drift_sum_le {d : ℕ} {a : CoefficientField d} {b : ℝ → Vec d → Vec d}
    {t Cd : ℝ} (hCd : 0 ≤ Cd) {y : Vec d} (hdB : ∀ j, |divDrift a b t y j| ≤ Cd)
    (g : EuclideanSpace ℝ (Fin d)) (c : ℝ) :
    |∑ j : Fin d, divDrift a b t y j * g.ofLp j * c| ≤ Real.sqrt d * Cd * ‖g‖ * |c| :=
  calc |∑ j : Fin d, divDrift a b t y j * g.ofLp j * c|
      ≤ ∑ j : Fin d, |divDrift a b t y j * g.ofLp j * c| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j : Fin d, Cd * |g.ofLp j| * |c| := Finset.sum_le_sum fun j _ => by
        rw [abs_mul, abs_mul]; exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hdB j) (abs_nonneg _)) (abs_nonneg _)
    _ = Cd * (∑ j : Fin d, |g.ofLp j|) * |c| := by simp only [← Finset.mul_sum, ← Finset.sum_mul]
    _ ≤ Cd * (Real.sqrt d * ‖g‖) * |c| := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (sum_abs_le_sqrt_norm g) hCd) (abs_nonneg _)
    _ = Real.sqrt d * Cd * ‖g‖ * |c| := by ring

private lemma integral_norm_mul_le_L2 {α E F : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [NormedAddCommGroup F] (f : Lp E 2 μ) (g : Lp F 2 μ) :
    ∫ y, ‖f y‖ * ‖g y‖ ∂μ ≤ ‖f‖ * ‖g‖ := by
  have h1 := real_inner_le_norm (Lp.memLp f).norm.toLp (Lp.memLp g).norm.toLp
  have h2 : inner ℝ ((Lp.memLp f).norm.toLp _) ((Lp.memLp g).norm.toLp _) = ∫ y, ‖f y‖ * ‖g y‖ ∂μ := by
    rw [L2.inner_def]; refine integral_congr_ae ?_
    filter_upwards [MemLp.coeFn_toLp (Lp.memLp f).norm, MemLp.coeFn_toLp (Lp.memLp g).norm] with y h1 h2
    rw [h1, h2, RCLike.inner_apply, conj_trivial]; ring
  have hn1 : ‖(Lp.memLp f).norm.toLp _‖ = ‖f‖ := by rw [Lp.norm_toLp, Lp.norm_def]; congr 1; exact eLpNorm_norm _ (Lp.aestronglyMeasurable _)
  have hn2 : ‖(Lp.memLp g).norm.toLp _‖ = ‖g‖ := by rw [Lp.norm_toLp, Lp.norm_def]; congr 1; exact eLpNorm_norm _ (Lp.aestronglyMeasurable _)
  rwa [h2, hn1, hn2] at h1

private lemma memLp_grad_coord {d : ℕ} {Ω : Set (Vec d)} (u : H01 Ω) (j : Fin d) :
    MemLp (fun y => (h01Grad u y).ofLp j) 2 (volumeOn Ω) :=
  (Lp.memLp (h01Grad u)).norm.mono'
    ((PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) j).comp_aestronglyMeasurable (Lp.aestronglyMeasurable _))
    (Eventually.of_forall fun y => by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (h01Grad u y) j)

section RotheForm
variable {d : ℕ} {Ω : Set (Vec d)} (hΩ : IsOpen Ω)
  (a : CoefficientField d) (b : ℝ → Vec d → Vec d)
  (ha : IsSmoothCoefficient a) (hb : ContDiff ℝ (⊤ : ℕ∞) (fun z : TimeVelocity d => b z.1 z.2))
  {t Ca Cd : ℝ} (hCa : 0 ≤ Ca) (hCd : 0 ≤ Cd)
  (haB : ∀ y ∈ Ω, ∀ i j, |a t y i j| ≤ Ca)
  (hdB : ∀ y ∈ Ω, ∀ j, |divDrift a b t y j| ≤ Cd)

include hΩ ha hb haB hdB in
private theorem rotheBilin_integrand_integrable (u v : H01 Ω) :
    Integrable (fun y =>
      ∑ i : Fin d, ∑ j : Fin d, a t y i j * (h01Grad u y).ofLp j * (h01Grad v y).ofLp i +
      ∑ j : Fin d, divDrift a b t y j * (h01Grad u y).ofLp j * h01Val v y) (volumeOn Ω) := by
  refine (integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => ?_).add
    (integrable_finsetSum _ fun j _ => ?_)
  · refine (((memLp_grad_coord u j).norm.const_mul Ca).mono'
      ((cd_a_t ha t i j).continuous.aestronglyMeasurable.mul (memLp_grad_coord u j).aestronglyMeasurable) ?_).integrable_mul
      (memLp_grad_coord v i)
    filter_upwards [ae_restrict_mem hΩ.measurableSet] with y hy
    dsimp only [Pi.mul_apply]; rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (haB y hy i j) (abs_nonneg _)
  · refine (((memLp_grad_coord u j).norm.const_mul Cd).mono'
      (((continuous_divDrift a b ha hb j).comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable.mul
        (memLp_grad_coord u j).aestronglyMeasurable) ?_).integrable_mul (Lp.memLp (h01Val v))
    filter_upwards [ae_restrict_mem hΩ.measurableSet] with y hy
    dsimp only [Pi.mul_apply, Function.comp_apply, id_eq]; rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hdB y hy j) (abs_nonneg _)

include hΩ ha hb hCa hCd haB hdB in
private theorem abs_rotheBilin_le (u v : H01 Ω) :
    |rotheBilin a b t u v| ≤ ((d : ℝ) * Ca + Real.sqrt d * Cd) * ‖u‖ * ‖v‖ := by
  have hg : Integrable (fun y => ‖h01Grad u y‖ * ‖h01Grad v y‖) (volumeOn Ω) :=
    (Lp.memLp (h01Grad u)).norm.integrable_mul (Lp.memLp (h01Grad v)).norm
  have hd : Integrable (fun y => ‖h01Grad u y‖ * ‖h01Val v y‖) (volumeOn Ω) :=
    (Lp.memLp (h01Grad u)).norm.integrable_mul (Lp.memLp (h01Val v)).norm
  have hpt : ∀ᵐ y ∂(volumeOn Ω),
      ‖∑ i : Fin d, ∑ j : Fin d, a t y i j * (h01Grad u y).ofLp j * (h01Grad v y).ofLp i +
        ∑ j : Fin d, divDrift a b t y j * (h01Grad u y).ofLp j * h01Val v y‖ ≤
      ((d : ℝ) * Ca) * (‖h01Grad u y‖ * ‖h01Grad v y‖) + (Real.sqrt d * Cd) * (‖h01Grad u y‖ * ‖h01Val v y‖) := by
    filter_upwards [ae_restrict_mem hΩ.measurableSet] with y hy
    rw [Real.norm_eq_abs]
    have h1 : |∑ i : Fin d, ∑ j : Fin d, a t y i j * (h01Grad u y).ofLp j * (h01Grad v y).ofLp i| ≤
        (d : ℝ) * Ca * (‖h01Grad u y‖ * ‖h01Grad v y‖) :=
      calc _ ≤ ∑ i : Fin d, ∑ j : Fin d, |a t y i j * (h01Grad u y).ofLp j * (h01Grad v y).ofLp i| :=
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _)
        _ ≤ ∑ i : Fin d, ∑ j : Fin d, Ca * (|(h01Grad u y).ofLp j| * |(h01Grad v y).ofLp i|) :=
            Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
              rw [abs_mul, abs_mul, mul_assoc]; exact mul_le_mul_of_nonneg_right (haB y hy i j) (by positivity)
        _ = Ca * ((∑ j : Fin d, |(h01Grad u y).ofLp j|) * (∑ i : Fin d, |(h01Grad v y).ofLp i|)) := by
            simp only [← Finset.mul_sum, ← Finset.sum_mul]
        _ ≤ Ca * ((Real.sqrt d * ‖h01Grad u y‖) * (Real.sqrt d * ‖h01Grad v y‖)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul (sum_abs_le_sqrt_norm _) (sum_abs_le_sqrt_norm _)
              (Finset.sum_nonneg fun _ _ => abs_nonneg _) (by positivity)) hCa
        _ = (d : ℝ) * Ca * (‖h01Grad u y‖ * ‖h01Grad v y‖) := by
            rw [show Ca * (Real.sqrt d * ‖h01Grad u y‖ * (Real.sqrt d * ‖h01Grad v y‖)) =
              (Real.sqrt d * Real.sqrt d) * Ca * (‖h01Grad u y‖ * ‖h01Grad v y‖) by ring,
              Real.mul_self_sqrt (Nat.cast_nonneg d)]
    have h2 := abs_drift_sum_le hCd (hdB y hy) (h01Grad u y) (h01Val v y)
    rw [← Real.norm_eq_abs, mul_assoc] at h2
    exact (abs_add_le _ _).trans (add_le_add h1 h2)
  calc |rotheBilin a b t u v|
      ≤ ∫ y, ‖_‖ ∂(volumeOn Ω) := by rw [← Real.norm_eq_abs]; exact norm_integral_le_integral_norm _
    _ ≤ ∫ y, (((d : ℝ) * Ca) * (‖h01Grad u y‖ * ‖h01Grad v y‖) + (Real.sqrt d * Cd) * (‖h01Grad u y‖ * ‖h01Val v y‖)) ∂(volumeOn Ω) :=
        integral_mono_ae (rotheBilin_integrand_integrable hΩ a b ha hb haB hdB u v).norm ((hg.const_mul _).add (hd.const_mul _)) hpt
    _ = ((d : ℝ) * Ca) * (∫ y, ‖h01Grad u y‖ * ‖h01Grad v y‖ ∂(volumeOn Ω)) +
          (Real.sqrt d * Cd) * (∫ y, ‖h01Grad u y‖ * ‖h01Val v y‖ ∂(volumeOn Ω)) := by
        rw [integral_add (hg.const_mul _) (hd.const_mul _), integral_const_mul, integral_const_mul]
    _ ≤ ((d : ℝ) * Ca) * (‖h01Grad u‖ * ‖h01Grad v‖) + (Real.sqrt d * Cd) * (‖h01Grad u‖ * ‖h01Val v‖) := by
        gcongr <;> exact integral_norm_mul_le_L2 _ _
    _ ≤ ((d : ℝ) * Ca) * (‖u‖ * ‖v‖) + (Real.sqrt d * Cd) * (‖u‖ * ‖v‖) := by
        gcongr <;> first | exact norm_grad_le _ | exact norm_val_le _
    _ = ((d : ℝ) * Ca + Real.sqrt d * Cd) * ‖u‖ * ‖v‖ := by ring

include hΩ ha hb haB hdB in
private lemma rotheBilin_add_left (u₁ u₂ v : H01 Ω) :
    rotheBilin a b t (u₁ + u₂) v = rotheBilin a b t u₁ v + rotheBilin a b t u₂ v := by
  unfold rotheBilin
  rw [← integral_add (rotheBilin_integrand_integrable hΩ a b ha hb haB hdB u₁ v)
    (rotheBilin_integrand_integrable hΩ a b ha hb haB hdB u₂ v)]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_add (h01Grad u₁) (h01Grad u₂)] with y hy
  have hgi : ∀ j, (h01Grad (u₁ + u₂) y).ofLp j = (h01Grad u₁ y).ofLp j + (h01Grad u₂ y).ofLp j := fun j => by
    change ((WithLp.ofLp (u₁.1 + u₂.1)).2 y).ofLp j = _; rw [WithLp.ofLp_add, Prod.snd_add, hy]; rfl
  simp_rw [hgi]; simp only [mul_add, add_mul, Finset.sum_add_distrib]; ring

include hΩ ha hb haB hdB in
private lemma rotheBilin_smul_left (c : ℝ) (u v : H01 Ω) :
    rotheBilin a b t (c • u) v = c * rotheBilin a b t u v := by
  unfold rotheBilin; rw [← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_smul c (h01Grad u)] with y hy
  have hgi : ∀ j, (h01Grad (c • u) y).ofLp j = c * (h01Grad u y).ofLp j := fun j => by
    change ((WithLp.ofLp (c • u.1)).2 y).ofLp j = _; rw [WithLp.ofLp_smul, Prod.smul_snd, hy]; rfl
  simp_rw [hgi]; simp only [mul_add, Finset.mul_sum]; congr 1 <;>
    refine Finset.sum_congr rfl fun i _ => ?_
  · exact Finset.sum_congr rfl fun j _ => by ring
  · ring

include hΩ ha hb haB hdB in
private lemma rotheBilin_add_right (u v₁ v₂ : H01 Ω) :
    rotheBilin a b t u (v₁ + v₂) = rotheBilin a b t u v₁ + rotheBilin a b t u v₂ := by
  unfold rotheBilin
  rw [← integral_add (rotheBilin_integrand_integrable hΩ a b ha hb haB hdB u v₁)
    (rotheBilin_integrand_integrable hΩ a b ha hb haB hdB u v₂)]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_add (h01Grad v₁) (h01Grad v₂), Lp.coeFn_add (h01Val v₁) (h01Val v₂)] with y hyg hyv
  have hgi : ∀ i, (h01Grad (v₁ + v₂) y).ofLp i = (h01Grad v₁ y).ofLp i + (h01Grad v₂ y).ofLp i := fun i => by
    change ((WithLp.ofLp (v₁.1 + v₂.1)).2 y).ofLp i = _; rw [WithLp.ofLp_add, Prod.snd_add, hyg]; rfl
  have hvi : h01Val (v₁ + v₂) y = h01Val v₁ y + h01Val v₂ y := by
    change (WithLp.ofLp (v₁.1 + v₂.1)).1 y = _; rw [WithLp.ofLp_add, Prod.fst_add, hyv]; rfl
  simp_rw [hgi, hvi]; simp only [mul_add, Finset.sum_add_distrib]; ring

include hΩ ha hb haB hdB in
private lemma rotheBilin_smul_right (c : ℝ) (u v : H01 Ω) :
    rotheBilin a b t u (c • v) = c * rotheBilin a b t u v := by
  unfold rotheBilin; rw [← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_smul c (h01Grad v), Lp.coeFn_smul c (h01Val v)] with y hyg hyv
  have hgi : ∀ i, (h01Grad (c • v) y).ofLp i = c * (h01Grad v y).ofLp i := fun i => by
    change ((WithLp.ofLp (c • v.1)).2 y).ofLp i = _; rw [WithLp.ofLp_smul, Prod.smul_snd, hyg]; rfl
  have hvi : h01Val (c • v) y = c * h01Val v y := by
    change (WithLp.ofLp (c • v.1)).1 y = _; rw [WithLp.ofLp_smul, Prod.smul_fst, hyv]; rfl
  simp_rw [hgi, hvi]; simp only [mul_add, Finset.mul_sum]; congr 1 <;>
    refine Finset.sum_congr rfl fun i _ => ?_
  · exact Finset.sum_congr rfl fun j _ => by ring
  · ring

include hΩ ha hb hCd haB hdB in
private theorem rotheBilin_posCut_lower {lam : ℝ} (hlam : 0 < lam) (hlo : HasLowerEllipticity lam a)
    (w v : H01 Ω) {M : ℝ}
    (hv1 : (h01Val v : Vec d → ℝ) =ᵐ[volumeOn Ω] fun y => posCut (h01Val w y - M))
    (hv2 : (h01Grad v : Vec d → EuclideanSpace ℝ (Fin d)) =ᵐ[volumeOn Ω]
      fun y => posCutDeriv (h01Val w y - M) • h01Grad w y)
    (hanti_int : Integrable (fun y => posCutAnti (h01Val w y - M)) (volumeOn Ω)) :
    -(3 * (d : ℝ) * Cd ^ 2 / (4 * lam)) * (∫ y, posCutAnti (h01Val w y - M) ∂(volumeOn Ω)) ≤
      rotheBilin a b t w v := by
  rw [← integral_const_mul]
  refine integral_mono_ae (hanti_int.const_mul _) (rotheBilin_integrand_integrable hΩ a b ha hb haB hdB w v) ?_
  filter_upwards [ae_restrict_mem hΩ.measurableSet, hv1, hv2] with y hy h1 h2
  rw [h1, h2]
  set s := h01Val w y - M; set g := h01Grad w y; set p := posCutDeriv s
  have hp0 : 0 ≤ p := (posCutDeriv_bounds s).1
  have hprinc : lam * p * ‖g‖ ^ 2 ≤ ∑ i : Fin d, ∑ j : Fin d, a t y i j * g.ofLp j * (p • g).ofLp i := by
    have heq : ∑ i : Fin d, ∑ j : Fin d, a t y i j * g.ofLp j * (p • g).ofLp i =
        p * ∑ i : Fin d, ∑ j : Fin d, a t y i j * g.ofLp j * g.ofLp i := by
      simp only [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
        change a t y i j * g.ofLp j * (p * g.ofLp i) = _; ring
    rw [heq]; nlinarith [rothe_quad_lower hlo t y g]
  have hdrift := abs_drift_sum_le hCd (hdB y hy) g (posCut s)
  rw [abs_of_nonneg (posCut_nonneg s)] at hdrift
  have hamgm : Real.sqrt d * Cd * ‖g‖ * posCut s ≤
      lam * p * ‖g‖ ^ 2 + (3 * (d : ℝ) * Cd ^ 2 / (4 * lam)) * posCutAnti s := by
    by_cases hs0 : s ≤ 0
    · simp only [posCut, hs0, ↓reduceIte, mul_zero]; positivity [posCutAnti_nonneg s]
    · push Not at hs0
      have hp_pos : 0 < p := by simp only [p, posCutDeriv, not_le.2 hs0, ↓reduceIte]; positivity
      have hsq := sq_nonneg (2 * lam * p * ‖g‖ - Real.sqrt d * Cd * posCut s)
      have hsr : (Real.sqrt d * Cd * posCut s) ^ 2 = (d : ℝ) * Cd ^ 2 * posCut s ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
      have h1 : Real.sqrt d * Cd * ‖g‖ * posCut s ≤ lam * p * ‖g‖ ^ 2 + (d : ℝ) * Cd ^ 2 * posCut s ^ 2 / (4 * lam * p) := by
        rw [← mul_le_mul_iff_right₀ (by positivity : 0 < 4 * lam * p), mul_add, mul_div_cancel₀ _ (by positivity)]
        nlinarith [hsr]
      have h2 : (d : ℝ) * Cd ^ 2 * posCut s ^ 2 / (4 * lam * p) ≤ (3 * (d : ℝ) * Cd ^ 2 / (4 * lam)) * posCutAnti s := by
        rw [div_le_iff₀ (by positivity), show (3 * (d : ℝ) * Cd ^ 2 / (4 * lam)) * posCutAnti s * (4 * lam * p) =
          (d : ℝ) * Cd ^ 2 * (3 * posCutAnti s * p) by field_simp]
        exact mul_le_mul_of_nonneg_left (posCut_sq_le_three_mul s) (by positivity)
      linarith
  linarith [(neg_le_neg hdrift).trans (neg_abs_le _)]

include hΩ ha hb hCa hCd haB hdB in
private theorem exists_rothe_step (hΩb : Bornology.IsBounded Ω) (F : TimeVelocity d → ℝ)
    (hF : ContDiff ℝ (⊤ : ℕ∞) F) {lam MF h : ℝ} (hlam : 0 < lam)
    (hlo : HasLowerEllipticity lam a) (hFB : ∀ y ∈ Ω, |F (t, y)| ≤ MF)
    (hh_pos : 0 < h) (hh_small : h * ((d : ℝ) * Cd ^ 2) ≤ lam) (u_prev : H01 Ω) :
    ∃ u_next : H01 Ω, ∀ v : H01 Ω,
      inner ℝ (h01Val u_next - h01Val u_prev) (h01Val v) + h * rotheBilin a b t u_next v =
        h * ∫ y, (-F (t, y)) * h01Val v y ∂(volumeOn Ω) := by
  have : IsFiniteMeasure (volumeOn Ω) := isFiniteMeasure_volumeOn hΩb
  let B : H01 Ω →L[ℝ] H01 Ω →L[ℝ] ℝ :=
    LinearMap.mkContinuous₂
      (LinearMap.mk₂ ℝ (fun u v => inner ℝ (h01Val u) (h01Val v) + h * rotheBilin a b t u v)
        (fun u₁ u₂ v => by simp only [rotheBilin_add_left hΩ a b ha hb haB hdB, h01Val, Submodule.coe_add, WithLp.ofLp_add, Prod.fst_add, inner_add_left]; ring)
        (fun c u v => by simp only [rotheBilin_smul_left hΩ a b ha hb haB hdB, h01Val, Submodule.coe_smul, WithLp.ofLp_smul, Prod.smul_fst, inner_smul_left, RCLike.conj_to_real, smul_eq_mul]; ring)
        (fun u v₁ v₂ => by simp only [rotheBilin_add_right hΩ a b ha hb haB hdB, h01Val, Submodule.coe_add, WithLp.ofLp_add, Prod.fst_add, inner_add_right]; ring)
        (fun c u v => by simp only [rotheBilin_smul_right hΩ a b ha hb haB hdB, h01Val, Submodule.coe_smul, WithLp.ofLp_smul, Prod.smul_fst, inner_smul_right, smul_eq_mul]; ring))
      (1 + h * ((d : ℝ) * Ca + Real.sqrt d * Cd))
      (fun u v => by
        rw [Real.norm_eq_abs]
        have h1 : |inner ℝ (h01Val u) (h01Val v)| ≤ ‖u‖ * ‖v‖ :=
          (abs_real_inner_le_norm _ _).trans (mul_le_mul (norm_val_le u) (norm_val_le v) (norm_nonneg _) (norm_nonneg _))
        have h2 := abs_rotheBilin_le hΩ a b ha hb hCa hCd haB hdB u v
        calc |inner ℝ (h01Val u) (h01Val v) + h * rotheBilin a b t u v|
            ≤ |inner ℝ (h01Val u) (h01Val v)| + |h * rotheBilin a b t u v| := abs_add_le _ _
          _ = |inner ℝ (h01Val u) (h01Val v)| + h * |rotheBilin a b t u v| := by rw [abs_mul, abs_of_pos hh_pos]
          _ ≤ ‖u‖ * ‖v‖ + h * (((d : ℝ) * Ca + Real.sqrt d * Cd) * ‖u‖ * ‖v‖) :=
              add_le_add h1 (mul_le_mul_of_nonneg_left h2 hh_pos.le)
          _ = _ := by ring)
  have hcoer : IsCoercive B := by
    refine ⟨min (1 / 2) (h * lam / 2), by positivity, fun u => ?_⟩
    have hrothe_lb : (lam / 2) * ‖h01Grad u‖ ^ 2 - ((d : ℝ) * Cd ^ 2 / (2 * lam)) * ‖h01Val u‖ ^ 2 ≤
        rotheBilin a b t u u := by
      have hnG : ‖h01Grad u‖ ^ 2 = ∫ y, ‖h01Grad u y‖ ^ 2 ∂(volumeOn Ω) := by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]
        exact integral_congr_ae (Eventually.of_forall fun y => real_inner_self_eq_norm_sq _)
      have hnV : ‖h01Val u‖ ^ 2 = ∫ y, (h01Val u y) ^ 2 ∂(volumeOn Ω) := by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]
        exact integral_congr_ae (Eventually.of_forall fun y => by simp [RCLike.inner_apply, sq])
      rw [hnG, hnV, ← integral_const_mul, ← integral_const_mul,
        ← integral_sub ((Lp.memLp (h01Grad u)).norm.integrable_sq.const_mul _) ((Lp.memLp (h01Val u)).integrable_sq.const_mul _)]
      refine integral_mono_ae (((Lp.memLp (h01Grad u)).norm.integrable_sq.const_mul _).sub
        ((Lp.memLp (h01Val u)).integrable_sq.const_mul _)) (rotheBilin_integrand_integrable hΩ a b ha hb haB hdB u u) ?_
      filter_upwards [ae_restrict_mem hΩ.measurableSet] with y hy
      set g := h01Grad u y
      have hsq := sq_nonneg (lam * ‖g‖ - Real.sqrt d * Cd * |h01Val u y|)
      have hsr : (Real.sqrt d * Cd * |h01Val u y|) ^ 2 = (d : ℝ) * Cd ^ 2 * (h01Val u y) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg d), sq_abs]
      have hamgm : Real.sqrt d * Cd * ‖g‖ * |h01Val u y| ≤ (lam / 2) * ‖g‖ ^ 2 + ((d : ℝ) * Cd ^ 2 / (2 * lam)) * (h01Val u y) ^ 2 := by
        rw [← mul_le_mul_iff_right₀ (by positivity : 0 < 2 * lam), mul_add,
          show 2 * lam * ((d : ℝ) * Cd ^ 2 / (2 * lam) * h01Val u y ^ 2) = (d : ℝ) * Cd ^ 2 * h01Val u y ^ 2 by field_simp]
        nlinarith [hsr]
      linarith [rothe_quad_lower hlo t y g, (neg_le_neg (abs_drift_sum_le hCd (hdB y hy) g (h01Val u y))).trans (neg_abs_le _)]
    have hcoeff : (1 / 2 : ℝ) ≤ 1 - h * ((d : ℝ) * Cd ^ 2 / (2 * lam)) := by
      have : h * ((d : ℝ) * Cd ^ 2 / (2 * lam)) ≤ 1 / 2 := by
        rw [show h * ((d : ℝ) * Cd ^ 2 / (2 * lam)) = (h * ((d : ℝ) * Cd ^ 2)) / (2 * lam) by ring,
          div_le_iff₀ (by positivity)]; linarith
      linarith
    have hB_eq : B u u = ‖h01Val u‖ ^ 2 + h * rotheBilin a b t u u := by
      change inner ℝ (h01Val u) (h01Val u) + _ = _; rw [real_inner_self_eq_norm_sq]
    rw [mul_assoc, ← sq, norm_sq_H01 u, mul_add, hB_eq]
    nlinarith [mul_le_mul_of_nonneg_left hrothe_lb hh_pos.le, min_le_left (1 / 2 : ℝ) (h * lam / 2),
      min_le_right (1 / 2 : ℝ) (h * lam / 2), sq_nonneg ‖h01Val u‖, sq_nonneg ‖h01Grad u‖]
  have hF_mem : MemLp (fun y => -F (t, y)) 2 (volumeOn Ω) :=
    MemLp.of_bound ((hF.continuous.comp (continuous_const.prodMk continuous_id)).neg.aestronglyMeasurable) MF
      (by filter_upwards [ae_restrict_mem hΩ.measurableSet] with y hy; simpa [Real.norm_eq_abs] using hFB y hy)
  let rhsLp : RScal Ω := h01Val u_prev + h • hF_mem.toLp _
  let L : StrongDual ℝ (H01 Ω) :=
    LinearMap.mkContinuous
      { toFun := fun v => inner ℝ rhsLp (h01Val v)
        map_add' := fun _ _ => inner_add_right _ _ _
        map_smul' := fun c v => by change inner ℝ rhsLp (c • h01Val v) = _; simp [inner_smul_right] }
      ‖rhsLp‖ (fun v => by rw [Real.norm_eq_abs]; exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (norm_val_le v) (norm_nonneg _)))
  let u_next : H01 Ω := hcoer.continuousLinearEquivOfBilin.symm ((InnerProductSpace.toDual ℝ (H01 Ω)).symm L)
  refine ⟨u_next, fun v => ?_⟩
  have hlm : B u_next v = L v := by
    have h1 := hcoer.continuousLinearEquivOfBilin_apply u_next v
    rw [ContinuousLinearEquiv.apply_symm_apply] at h1
    rw [← h1]; exact InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (E := H01 Ω) (y := L) (x := v)
  have hLv : L v = inner ℝ (h01Val u_prev) (h01Val v) + h * ∫ y, (-F (t, y)) * h01Val v y ∂(volumeOn Ω) := by
    change inner ℝ (h01Val u_prev + h • hF_mem.toLp _) (h01Val v) = _
    rw [inner_add_left, inner_smul_left, RCLike.conj_to_real]; congr 2; rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [MemLp.coeFn_toLp hF_mem] with y hy; rw [hy, RCLike.inner_apply, conj_trivial]; ring
  change inner ℝ (h01Val u_next) (h01Val v) + h * rotheBilin a b t u_next v = L v at hlm
  rw [inner_sub_left]; linarith

include hΩ ha hb hCa hCd haB hdB in
private theorem rotheBilin_barrier_eq (hΩb : Bornology.IsBounded Ω)
    (q : Vec d → ℝ) (hq : ContDiff ℝ (⊤ : ℕ∞) q) (Q : H01 Ω)
    (hQ2 : (h01Grad Q : Vec d → EuclideanSpace ℝ (Fin d)) =ᵐ[volumeOn Ω]
      fun y => WithLp.toLp 2 (classicalGradient q y)) (v : H01 Ω) :
    rotheBilin a b t Q v =
      ∫ y, (-scalarParabolicZeroOrderOperator a b (fun _ _ => 0) (fun p => q p.2) (t, y)) *
        h01Val v y ∂(volumeOn Ω) := by
  have : IsFiniteMeasure (volumeOn Ω) := isFiniteMeasure_volumeOn hΩb
  let Lq : Vec d → ℝ := fun y => -scalarParabolicZeroOrderOperator a b (fun _ _ => 0) (fun p => q p.2) (t, y)
  have hLq_eq : ∀ y, Lq y = -(∑ i : Fin d, ∑ j : Fin d, a t y i j * (fderiv ℝ (classicalGradient q) y (basisVec i)) j +
      ∑ j : Fin d, b t y j * classicalGradient q y j) := fun y => by
    simp only [Lq, scalarParabolicZeroOrderOperator, scalarParabolicOperator, matrixContraction,
      vecDot, scalarSpatialHessian, scalarSpatialGradient, scalarTimeDerivative, deriv_const, zero_add, zero_mul, add_zero]
  have hcg : ContDiff ℝ 1 (classicalGradient q) :=
    contDiff_pi.2 fun j => (hq.fderiv_right (m := (1 : ℕ∞)) (by simp)).clm_apply contDiff_const
  have hLq_cont : Continuous Lq := by
    rw [show Lq = _ from funext hLq_eq]
    exact ((continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      (cd_a_t ha t i j).continuous.mul ((continuous_apply j).comp ((hcg.continuous_fderiv one_ne_zero).clm_apply continuous_const))).add
      (continuous_finsetSum _ fun j _ => (cd_b_t hb t j).continuous.mul ((continuous_apply j).comp hcg.continuous))).neg
  obtain ⟨CL, hCL⟩ := hΩb.isCompact_closure.exists_bound_of_continuousOn hLq_cont.continuousOn
  have hLq_mem : MemLp Lq 2 (volumeOn Ω) := MemLp.of_bound hLq_cont.aestronglyMeasurable CL
    (by filter_upwards [ae_restrict_mem hΩ.measurableSet] with y hy; exact hCL y (subset_closure hy))
  obtain ⟨φ, hφ, htend⟩ := exists_cc1_tendsto v
  have hL_cont : Continuous (fun w : H01 Ω => rotheBilin a b t Q w) := by
    rw [Metric.continuous_iff]; intro w ε hε
    let K := ((d : ℝ) * Ca + Real.sqrt d * Cd) * ‖Q‖ + 1
    refine ⟨ε / K, by positivity, fun w' hw' => ?_⟩
    rw [Real.dist_eq, show rotheBilin a b t Q w' - rotheBilin a b t Q w = rotheBilin a b t Q (w' - w) by
      have := rotheBilin_add_right hΩ a b ha hb haB hdB Q (w' - w) w; rw [sub_add_cancel] at this; linarith]
    rw [dist_eq_norm] at hw'
    have hK : 0 < K := by dsimp [K]; positivity
    calc |rotheBilin a b t Q (w' - w)| ≤ ((d : ℝ) * Ca + Real.sqrt d * Cd) * ‖Q‖ * ‖w' - w‖ :=
          abs_rotheBilin_le hΩ a b ha hb hCa hCd haB hdB Q (w' - w)
      _ ≤ K * ‖w' - w‖ := mul_le_mul_of_nonneg_right (by dsimp [K]; linarith) (norm_nonneg _)
      _ < K * (ε / K) := mul_lt_mul_of_pos_left hw' hK
      _ = ε := mul_div_cancel₀ ε hK.ne'
  have hR_cont : Continuous (fun w : H01 Ω => ∫ y, Lq y * h01Val w y ∂(volumeOn Ω)) := by
    have hR_eq : ∀ w : H01 Ω, ∫ y, Lq y * h01Val w y ∂(volumeOn Ω) = inner ℝ (hLq_mem.toLp Lq) (h01Val w) := fun w => by
      rw [L2.inner_def]; refine integral_congr_ae ?_
      filter_upwards [MemLp.coeFn_toLp hLq_mem] with y hy; rw [hy, RCLike.inner_apply, conj_trivial]; ring
    simp_rw [hR_eq]
    exact continuous_const.inner ((continuous_fst.comp (WithLp.prodContinuousLinearEquiv 2 ℝ (RScal Ω) (RVec Ω)).continuous).comp continuous_subtype_val)
  let seq : ℕ → H01 Ω := fun n => ⟨cc1Embed (φ n) (hφ n), subset_closure ⟨φ n, hφ n, rfl⟩⟩
  have hseq : Tendsto seq atTop (𝓝 v) := tendsto_subtype_rng.2 htend
  refine tendsto_nhds_unique ((hL_cont.tendsto v).comp hseq)
    (((hR_cont.tendsto v).comp hseq).congr fun n => ?_)
  symm; dsimp only [Function.comp_def]
  have hLHS : rotheBilin a b t Q (seq n) =
      ∫ y : Vec d, (∑ i : Fin d, ∑ j : Fin d, a t y i j * classicalGradient q y j * classicalGradient (φ n) y i +
        ∑ j : Fin d, divDrift a b t y j * classicalGradient q y j * φ n y) := by
    have h1 : rotheBilin a b t Q (seq n) =
        ∫ y, (∑ i : Fin d, ∑ j : Fin d, a t y i j * classicalGradient q y j * classicalGradient (φ n) y i +
          ∑ j : Fin d, divDrift a b t y j * classicalGradient q y j * φ n y) ∂(volumeOn Ω) := by
      unfold rotheBilin; refine integral_congr_ae ?_
      filter_upwards [hQ2, cc1Embed_fst (φ n) (hφ n), cc1Embed_snd (φ n) (hφ n)] with y hq' hf' hg'
      have h1' : ∀ j, (h01Grad Q y).ofLp j = classicalGradient q y j := fun j => by rw [hq']
      have h2' : ∀ i, (h01Grad (seq n) y).ofLp i = classicalGradient (φ n) y i := fun i => by
        change ((WithLp.ofLp (cc1Embed (φ n) (hφ n))).2 y).ofLp i = _; rw [hg']
      simp_rw [h1', h2', show h01Val (seq n) y = φ n y from hf']
    rw [h1, volumeOn]
    exact setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => by
      have hnot : y ∉ tsupport (φ n) := fun h => hy ((hφ n).2.2 h)
      have hg0 : ∀ i, classicalGradient (φ n) y i = 0 := fun i =>
        image_eq_zero_of_notMem_tsupport (f := fun w => fderiv ℝ (φ n) w (basisVec i))
          fun h => hnot (tsupport_fderiv_apply_subset ℝ (basisVec i) h)
      simp only [image_eq_zero_of_notMem_tsupport hnot, mul_zero, Finset.sum_const_zero, add_zero]
      exact Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => by rw [hg0 i, mul_zero]
  have hRHS : ∫ y, Lq y * h01Val (seq n) y ∂(volumeOn Ω) = ∫ y : Vec d, Lq y * φ n y := by
    rw [integral_congr_ae ((cc1Embed_fst (φ n) (hφ n)).mono fun y hy => by change Lq y * _ = _; rw [hy]), volumeOn]
    exact setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => by
      simp [image_eq_zero_of_notMem_tsupport (fun h => hy ((hφ n).2.2 h))]
  rw [hLHS, hRHS]
  have hqj : ∀ j, ContDiff ℝ 1 (fun w => classicalGradient q w j) := fun j =>
    (hq.fderiv_right (m := (1 : ℕ∞)) (by simp)).clm_apply contDiff_const
  have hint_t1 : ∀ i j : Fin d, Integrable (fun y : Vec d => a t y i j * classicalGradient q y j * classicalGradient (φ n) y i) volume := fun i j =>
    (((cd_a_t ha t i j).continuous.mul (hqj j).continuous).mul (((hφ n).1.continuous_fderiv one_ne_zero).clm_apply continuous_const)).integrable_of_hasCompactSupport
      ((hφ n).2.1.fderiv_apply (𝕜 := ℝ) (basisVec i)).mul_left
  have hint_neg : ∀ i j : Fin d, Integrable (fun y : Vec d =>
      -((fderiv ℝ (fun w => a t w i j) y (basisVec i) * classicalGradient q y j +
          a t y i j * (fderiv ℝ (classicalGradient q) y (basisVec i)) j) * φ n y)) volume := fun i j =>
    ((((((cd_a_t ha t i j).continuous_fderiv (by simp)).clm_apply continuous_const).mul (hqj j).continuous).add
      ((cd_a_t ha t i j).continuous.mul ((continuous_apply j).comp ((hcg.continuous_fderiv one_ne_zero).clm_apply continuous_const)))
      |>.mul (hφ n).1.continuous).neg).integrable_of_hasCompactSupport (hφ n).2.1.mul_left.neg
  have hint_t2 : ∀ j : Fin d, Integrable (fun y : Vec d => divDrift a b t y j * classicalGradient q y j * φ n y) volume := fun j =>
    ((((continuous_divDrift a b ha hb j).comp (continuous_const.prodMk continuous_id)).mul (hqj j).continuous).mul
      (hφ n).1.continuous).integrable_of_hasCompactSupport (hφ n).2.1.mul_left
  have hibp_ij : ∀ i j : Fin d, ∫ y : Vec d, a t y i j * classicalGradient q y j * classicalGradient (φ n) y i =
      ∫ y : Vec d, -((fderiv ℝ (fun w => a t w i j) y (basisVec i) * classicalGradient q y j +
          a t y i j * (fderiv ℝ (classicalGradient q) y (basisVec i)) j) * φ n y) := fun i j => by
    have hprod0 := integral_fderiv_eq_zero_of_cc1 (fun w => (a t w i j * classicalGradient q w j) * φ n w)
      ((((cd_a_t ha t i j).of_le (by simp)).mul (hqj j)).mul (hφ n).1) (hφ n).2.1.mul_left i
    have hfd_eq : ∀ y, fderiv ℝ (fun w => (a t w i j * classicalGradient q w j) * φ n w) y (basisVec i) =
        (fderiv ℝ (fun w => a t w i j) y (basisVec i) * classicalGradient q y j +
          a t y i j * (fderiv ℝ (classicalGradient q) y (basisVec i)) j) * φ n y +
        a t y i j * classicalGradient q y j * classicalGradient (φ n) y i := fun y => by
      have hproj : (fderiv ℝ (fun w => classicalGradient q w j) y) (basisVec i) = (fderiv ℝ (classicalGradient q) y (basisVec i)) j :=
        congrArg (fun L => L (basisVec i))
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) j).hasFDerivAt.comp y
            (hcg.differentiable one_ne_zero y).hasFDerivAt).fderiv
      have hmul := (((cd_a_t ha t i j).differentiable (by simp) y).hasFDerivAt.fun_mul
        ((hqj j).differentiable one_ne_zero y).hasFDerivAt).fun_mul ((hφ n).1.differentiable one_ne_zero y).hasFDerivAt
      rw [hmul.fderiv]; simp only [add_apply, smul_apply, smul_eq_mul]; rw [hproj]; simp only [classicalGradient]; ring
    simp_rw [hfd_eq] at hprod0
    rw [integral_add (by simpa using (hint_neg i j).neg) (hint_t1 i j)] at hprod0
    rw [integral_neg]; linarith
  rw [integral_add (integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hint_t1 i j) (integrable_finsetSum _ fun j _ => hint_t2 j),
    integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hint_t1 i j]
  simp_rw [integral_finsetSum _ fun j _ => hint_t1 _ j, hibp_ij, ← integral_finsetSum _ fun j _ => hint_neg _ j]
  rw [← integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hint_neg i j,
    ← integral_add (integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hint_neg i j) (integrable_finsetSum _ fun j _ => hint_t2 j)]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  dsimp only; rw [hLq_eq y]
  simp only [divDrift, sub_mul, add_mul, neg_mul, neg_add, Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_neg_distrib]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun j i => fderiv ℝ (fun w => a t w i j) y (basisVec i) * classicalGradient q y j * φ n y)]
  ring

include ha hb in
private theorem rotheBilin_ibp_test (u : H01 Ω) (φ : Vec d → ℝ) (hφ2 : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hφc : HasCompactSupport φ) (hφs : tsupport φ ⊆ Ω) :
    rotheBilin a b t u ⟨cc1Embed φ ⟨hφ2.of_le (by simp), hφc, hφs⟩,
      subset_closure ⟨φ, ⟨hφ2.of_le (by simp), hφc, hφs⟩, rfl⟩⟩ =
    - ∫ y, h01Val u y *
        (∑ j : Fin d, fderiv ℝ (fun w => ∑ i : Fin d,
            fderiv ℝ (fun z => a t z i j * φ z) w (basisVec i)) y (basisVec j) -
          ∑ j : Fin d, fderiv ℝ (fun w => b t w j * φ w) y (basisVec j)) ∂(volumeOn Ω) := by
  have hφ1 : IsCc1 Ω φ := ⟨hφ2.of_le (by simp), hφc, hφs⟩
  have hcc1_a : ∀ i j : Fin d, IsCc1 Ω (fun w => a t w i j * classicalGradient φ w i) := fun i j =>
    ⟨((cd_a_t ha t i j).of_le (by simp)).mul ((hφ2.fderiv_right (m := (1 : ℕ∞)) (by simp)).clm_apply contDiff_const),
     (hφc.fderiv_apply (𝕜 := ℝ) (basisVec i)).mul_left,
     (tsupport_mul_subset_right.trans (tsupport_fderiv_apply_subset ℝ (basisVec i))).trans hφs⟩
  have hcc1_d : ∀ j : Fin d, IsCc1 Ω (fun w => divDrift a b t w j * φ w) := fun j =>
    ⟨((ContDiff.sum fun i _ => ((cd_a_t ha t i j).fderiv_right (m := (1 : ℕ∞)) (by simp)).clm_apply contDiff_const).sub
      ((cd_b_t hb t j).of_le (by simp))).mul hφ1.1,
     hφc.mul_left, tsupport_mul_subset_right.trans hφs⟩
  have hint_t1 : ∀ i j : Fin d, Integrable (fun y => a t y i j * (h01Grad u y).ofLp j * classicalGradient φ y i) (volumeOn Ω) := fun i j =>
    ((memLp_grad_coord u j).integrable_mul ((hcc1_a i j).1.continuous.memLp_of_hasCompactSupport (p := 2) (hcc1_a i j).2.1)).congr
      (Eventually.of_forall fun y => by dsimp only [Pi.mul_apply]; ring)
  have hint_t2 : ∀ j : Fin d, Integrable (fun y => divDrift a b t y j * (h01Grad u y).ofLp j * φ y) (volumeOn Ω) := fun j =>
    ((memLp_grad_coord u j).integrable_mul ((hcc1_d j).1.continuous.memLp_of_hasCompactSupport (p := 2) (hcc1_d j).2.1)).congr
      (Eventually.of_forall fun y => by dsimp only [Pi.mul_apply]; ring)
  have h1 : rotheBilin a b t u ⟨cc1Embed φ hφ1, subset_closure ⟨φ, hφ1, rfl⟩⟩ =
      (∑ i : Fin d, ∑ j : Fin d, ∫ y, (h01Grad u y).ofLp j * (a t y i j * classicalGradient φ y i) ∂(volumeOn Ω)) +
      (∑ j : Fin d, ∫ y, (h01Grad u y).ofLp j * (divDrift a b t y j * φ y) ∂(volumeOn Ω)) := by
    have h0 : rotheBilin a b t u ⟨cc1Embed φ hφ1, subset_closure ⟨φ, hφ1, rfl⟩⟩ =
        ∫ y, (∑ i : Fin d, ∑ j : Fin d, a t y i j * (h01Grad u y).ofLp j * classicalGradient φ y i +
          ∑ j : Fin d, divDrift a b t y j * (h01Grad u y).ofLp j * φ y) ∂(volumeOn Ω) := by
      unfold rotheBilin; refine integral_congr_ae ?_
      filter_upwards [cc1Embed_fst φ hφ1, cc1Embed_snd φ hφ1] with y hf' hg'
      have hgi : ∀ i, (h01Grad ⟨cc1Embed φ hφ1, subset_closure ⟨φ, hφ1, rfl⟩⟩ y).ofLp i = classicalGradient φ y i := fun i => by
        change ((WithLp.ofLp (cc1Embed φ hφ1)).2 y).ofLp i = _; rw [hg']
      simp_rw [hgi, show h01Val ⟨cc1Embed φ hφ1, subset_closure ⟨φ, hφ1, rfl⟩⟩ y = φ y from hf']
    rw [h0, integral_add (integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hint_t1 i j)
      (integrable_finsetSum _ fun j _ => hint_t2 j),
      integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hint_t1 i j,
      integral_finsetSum _ fun j _ => hint_t2 j]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [integral_finsetSum _ fun j _ => hint_t1 i j]
      exact Finset.sum_congr rfl fun j _ => integral_congr_ae (Eventually.of_forall fun y => by ring)
    · exact Finset.sum_congr rfl fun j _ => integral_congr_ae (Eventually.of_forall fun y => by ring)
  rw [h1, Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ibp_H01 u _ (hcc1_a i j) j,
    Finset.sum_congr rfl fun j _ => ibp_H01 u _ (hcc1_d j) j]
  simp only [Finset.sum_neg_distrib, ← neg_add]; congr 1
  have hint_a : ∀ i j : Fin d, Integrable (fun y => h01Val u y * classicalGradient (fun w => a t w i j * classicalGradient φ w i) y j) (volumeOn Ω) := fun i j =>
    (Lp.memLp (h01Val u)).integrable_mul
      ((((hcc1_a i j).1.continuous_fderiv one_ne_zero).clm_apply continuous_const).memLp_of_hasCompactSupport (p := 2)
        ((hcc1_a i j).2.1.fderiv_apply (𝕜 := ℝ) (basisVec j)))
  have hint_d : ∀ j : Fin d, Integrable (fun y => h01Val u y * classicalGradient (fun w => divDrift a b t w j * φ w) y j) (volumeOn Ω) := fun j =>
    (Lp.memLp (h01Val u)).integrable_mul
      ((((hcc1_d j).1.continuous_fderiv one_ne_zero).clm_apply continuous_const).memLp_of_hasCompactSupport (p := 2)
        ((hcc1_d j).2.1.fderiv_apply (𝕜 := ℝ) (basisVec j)))
  simp_rw [← integral_finsetSum _ fun j _ => hint_a _ j]
  rw [← integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hint_a i j,
    ← integral_finsetSum _ fun j _ => hint_d j,
    ← integral_add (integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hint_a i j) (integrable_finsetSum _ fun j _ => hint_d j)]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  dsimp only
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := fun i j => h01Val u y * classicalGradient (fun w => a t w i j * classicalGradient φ w i) y j),
    ← Finset.sum_add_distrib, mul_sub, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.mul_sum, ← mul_add, ← mul_sub]; congr 1
  have hterm : (fun w : Vec d => ∑ i : Fin d, fderiv ℝ (fun z => a t z i j * φ z) w (basisVec i)) =
      fun w => (∑ i : Fin d, a t w i j * classicalGradient φ w i) +
        (∑ i : Fin d, fderiv ℝ (fun z => a t z i j) w (basisVec i)) * φ w := by
    funext w; rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [fderiv_fun_mul ((cd_a_t ha t i j).differentiable (by simp) w) (hφ2.differentiable (by simp) w)]
    simp [classicalGradient]; ring
  rw [hterm]
  have hd_a : ∀ i : Fin d, DifferentiableAt ℝ (fun w => a t w i j * classicalGradient φ w i) y := fun i => (hcc1_a i j).1.differentiable one_ne_zero y
  have hd_div : DifferentiableAt ℝ (fun w => (∑ i : Fin d, fderiv ℝ (fun z => a t z i j) w (basisVec i)) * φ w) y :=
    (DifferentiableAt.fun_sum fun i _ => (((cd_a_t ha t i j).fderiv_right (m := (1 : ℕ∞)) (by simp)).clm_apply contDiff_const).differentiable one_ne_zero y).mul
      (hφ2.differentiable (by simp) y)
  have hd_b : DifferentiableAt ℝ (fun w => b t w j * φ w) y :=
    ((cd_b_t hb t j).differentiable (by simp) y).mul (hφ2.differentiable (by simp) y)
  rw [show (fun w => divDrift a b t w j * φ w) = fun w => (∑ i : Fin d, fderiv ℝ (fun z => a t z i j) w (basisVec i)) * φ w - b t w j * φ w from
      funext fun w => by simp [divDrift, sub_mul],
    fderiv_fun_add (DifferentiableAt.fun_sum fun i _ => hd_a i) hd_div, fderiv_fun_sum fun i _ => hd_a i]
  change (∑ i : Fin d, fderiv ℝ (fun w => a t w i j * classicalGradient φ w i) y (basisVec j)) +
    fderiv ℝ (fun w => (∑ i : Fin d, fderiv ℝ (fun z => a t z i j) w (basisVec i)) * φ w - b t w j * φ w) y (basisVec j) = _
  rw [fderiv_fun_sub hd_div hd_b]; simp only [sub_apply, add_apply, sum_apply]; ring

end RotheForm

/-! ## Part 5: Weak `L²` compactness, discrete barrier bounds, and Rothe limit -/

private theorem exists_weak_subseq_hilbert {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (x : ℕ → H) {R : ℝ} (hR : ∀ n, ‖x n‖ ≤ R) :
    ∃ (σ : ℕ → ℕ) (w : H), StrictMono σ ∧
      ∀ v : H, Tendsto (fun m => inner ℝ (x (σ m)) v) atTop (𝓝 (inner ℝ w v)) := by
  let S : Submodule ℝ H := (Submodule.span ℝ (Set.range x)).topologicalClosure
  have : CompleteSpace S := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  have : S.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace S
  have : TopologicalSpace.SeparableSpace S := by
    let gen : (ℕ →₀ ℚ) → S := fun f =>
      ⟨f.sum fun n q => (q : ℝ) • x n, subset_closure (Submodule.sum_mem _ fun n _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨n, rfl⟩))⟩
    refine ⟨⟨Set.range gen, Set.countable_range gen, ?_⟩⟩
    rw [dense_iff_closure_eq, Set.eq_univ_iff_forall]; intro ⟨u, hu⟩
    rw [Metric.mem_closure_iff]; intro ε hε
    obtain ⟨y, hy_span, hy_dist⟩ := Metric.mem_closure_iff.1 hu (ε / 2) (by linarith)
    change y ∈ Submodule.span ℝ (Set.range x) at hy_span
    obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hy_span
    let M : ℝ := (c.support.sum fun n => ‖x n‖) + 1
    have hM : 0 < M := add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun _ _ => norm_nonneg _) one_pos
    choose q hq using fun n : ℕ => show ∃ q : ℚ, |(q : ℝ) - c n| < ε / (2 * M) by
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (sub_lt_self (c n) (by positivity : 0 < ε / (2 * M)))
      exact ⟨q, abs_lt.2 ⟨by linarith, by linarith⟩⟩
    let f : ℕ →₀ ℚ := Finsupp.onFinset c.support (fun n => if n ∈ c.support then q n else 0) fun n hn => by
      by_contra h; exact hn (if_neg h)
    refine ⟨gen f, ⟨f, rfl⟩, (dist_triangle u (c.sum fun n a => a • x n) _).trans_lt ?_⟩
    have hdist2 : dist (c.sum fun n a => a • x n) (f.sum fun n r => (r : ℝ) • x n) < ε / 2 := by
      rw [dist_eq_norm, Finsupp.sum, Finsupp.sum]
      have hsub : f.support ⊆ c.support := fun n hn => by
        by_contra hnc; rw [Finsupp.mem_support_iff] at hn
        exact hn (by dsimp only [f]; rw [Finsupp.onFinset_apply, if_neg hnc])
      rw [Finset.sum_subset hsub (fun n _ hn => by rw [Finsupp.notMem_support_iff.1 hn]; simp), ← Finset.sum_sub_distrib]
      calc ‖∑ n ∈ c.support, (c n • x n - (f n : ℝ) • x n)‖
          ≤ ∑ n ∈ c.support, ‖c n • x n - (f n : ℝ) • x n‖ := norm_sum_le _ _
        _ = ∑ n ∈ c.support, |c n - (q n : ℝ)| * ‖x n‖ := Finset.sum_congr rfl fun n hn => by
            rw [← sub_smul, norm_smul, Real.norm_eq_abs]; dsimp only [f]; rw [Finsupp.onFinset_apply, if_pos hn]
        _ ≤ ∑ n ∈ c.support, (ε / (2 * M)) * ‖x n‖ := Finset.sum_le_sum fun n _ =>
            mul_le_mul_of_nonneg_right (by rw [abs_sub_comm]; exact (hq n).le) (norm_nonneg _)
        _ = (ε / (2 * M)) * ∑ n ∈ c.support, ‖x n‖ := by rw [← Finset.mul_sum]
        _ < (ε / (2 * M)) * M := mul_lt_mul_of_pos_left (lt_add_one _) (by positivity)
        _ = ε / 2 := by field_simp
    linarith
  let e : S ≃ₗᵢ[ℝ] StrongDual ℝ S := InnerProductSpace.toDual ℝ S
  let xS : ℕ → S := fun n => ⟨x n, subset_closure (Submodule.subset_span ⟨n, rfl⟩)⟩
  let y : ℕ → WeakDual ℝ S := fun n => WeakDual.toStrongDual.symm (e (xS n))
  obtain ⟨z, _, σ, hσ, hlim⟩ := (WeakDual.isSeqCompact_closedBall ℝ S (0 : StrongDual ℝ S) R) fun n => by
    change WeakDual.toStrongDual (WeakDual.toStrongDual.symm (e (xS n))) ∈ Metric.closedBall (0 : StrongDual ℝ S) R
    rw [LinearEquiv.apply_symm_apply]; change dist (e (xS n)) 0 ≤ R
    rw [← e.map_zero, e.dist_map, dist_zero_right]; exact hR n
  let wS : S := e.symm (WeakDual.toStrongDual z)
  refine ⟨σ, wS.1, hσ, fun v => ?_⟩
  have heval := ((WeakDual.eval_continuous (S.orthogonalProjection v)).tendsto z).comp hlim
  have hproj : ∀ u : S, inner ℝ u.1 (S.orthogonalProjection v : H) = inner ℝ u.1 v := fun u => by
    have h0 : inner ℝ u.1 (v - (S.orthogonalProjection v : H)) = 0 :=
      Submodule.inner_right_of_mem_orthogonal u.2 (S.sub_starProjection_mem_orthogonal v)
    rw [inner_sub_right] at h0; linarith
  have hlim_eq : z (S.orthogonalProjection v) = inner ℝ wS.1 v := by
    change (WeakDual.toStrongDual z) (S.orthogonalProjection v) = _
    rw [← InnerProductSpace.toDual_symm_apply]; exact hproj wS
  rw [hlim_eq] at heval
  exact heval.congr fun m => by
    change (e (xS (σ m))) (S.orthogonalProjection v) = _
    rw [InnerProductSpace.toDual_apply_apply]; exact hproj (xS (σ m))

private theorem ae_le_of_weak_limit_L2 {α : Type*} [MeasurableSpace α] {ν : Measure α}
    [IsFiniteMeasure ν] {U : ℕ → Lp ℝ 2 ν} {W g : Lp ℝ 2 ν}
    (hweak : ∀ v : Lp ℝ 2 ν, Tendsto (fun m => inner ℝ (U m) v) atTop (𝓝 (inner ℝ W v)))
    {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0))
    (hle : ∀ m, ∀ᵐ z ∂ν, U m z ≤ g z + ε m) : ∀ᵐ z ∂ν, W z ≤ g z := by
  let ψ_fun : α → ℝ := fun z => max (W z - g z) 0
  have hψ_mem : MemLp ψ_fun 2 ν := ((Lp.memLp W).sub (Lp.memLp g)).norm.mono'
    (((Lp.aestronglyMeasurable W).sub (Lp.aestronglyMeasurable g)).sup aestronglyMeasurable_const)
    (Eventually.of_forall fun z => by rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]; exact max_le (le_abs_self _) (abs_nonneg _))
  let ψ : Lp ℝ 2 ν := hψ_mem.toLp ψ_fun
  have hψ_coe : (ψ : α → ℝ) =ᵐ[ν] ψ_fun := MemLp.coeFn_toLp hψ_mem
  have hle_m : ∀ m, inner ℝ (U m) ψ - inner ℝ g ψ ≤ ε m * ∫ z, ψ_fun z ∂ν := fun m => by
    rw [L2.inner_def, L2.inner_def, ← integral_sub (L2.integrable_inner (U m) ψ) (L2.integrable_inner g ψ), ← integral_const_mul]
    refine integral_mono_ae ((L2.integrable_inner (U m) ψ).sub (L2.integrable_inner g ψ)) ((hψ_mem.integrable one_le_two).const_mul _) ?_
    filter_upwards [hle m, hψ_coe] with z hzm hψz
    simp only [RCLike.inner_apply, conj_trivial, hψz]; nlinarith [le_max_right (W z - g z) 0, hzm]
  have hnonpos : inner ℝ W ψ - inner ℝ g ψ ≤ 0 :=
    le_of_tendsto_of_tendsto ((hweak ψ).sub_const _) (by simpa using hε.mul_const (∫ z, ψ_fun z ∂ν)) (Eventually.of_forall hle_m)
  have hsq_eq : inner ℝ W ψ - inner ℝ g ψ = ∫ z, ψ_fun z ^ 2 ∂ν := by
    rw [L2.inner_def, L2.inner_def, ← integral_sub (L2.integrable_inner W ψ) (L2.integrable_inner g ψ)]
    refine integral_congr_ae ?_
    filter_upwards [hψ_coe] with z hψz
    simp only [RCLike.inner_apply, conj_trivial, hψz, ψ_fun]
    rcases le_or_gt (W z - g z) 0 with h | h
    · rw [max_eq_right h]; ring
    · rw [max_eq_left h.le]; ring
  rw [hsq_eq] at hnonpos
  have hae0 : (fun z => ψ_fun z ^ 2) =ᵐ[ν] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _)
      ((hψ_mem.integrable_mul hψ_mem).congr (Eventually.of_forall fun _ => by simp [pow_two]))).1
      (le_antisymm hnonpos (integral_nonneg fun _ => sq_nonneg _))
  filter_upwards [hae0] with z hz
  linarith [le_max_left (W z - g z) 0, sq_eq_zero_iff.1 hz]

private lemma ae_abs_le_of_weak_limit_L2 {α : Type*} [MeasurableSpace α] {ν : Measure α}
    [IsFiniteMeasure ν] {U : ℕ → Lp ℝ 2 ν} {W : Lp ℝ 2 ν} {g_fun : α → ℝ} (hg : MemLp g_fun 2 ν)
    (hweak : ∀ v : Lp ℝ 2 ν, Tendsto (fun m => inner ℝ (U m) v) atTop (𝓝 (inner ℝ W v)))
    {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0))
    (hle : ∀ m, ∀ᵐ z ∂ν, |U m z| ≤ g_fun z + ε m) : ∀ᵐ z ∂ν, |W z| ≤ g_fun z := by
  have hup := ae_le_of_weak_limit_L2 hweak hε (g := hg.toLp g_fun) fun m => by
    filter_upwards [hle m, MemLp.coeFn_toLp hg] with z h1 h2; rw [h2]; exact (le_abs_self _).trans h1
  have hlo := ae_le_of_weak_limit_L2 (W := -W) (U := fun m => -U m) (g := hg.toLp g_fun)
    (fun v => by simpa only [inner_neg_left] using (hweak v).neg) hε fun m => by
      filter_upwards [Lp.coeFn_neg (U m), hle m, MemLp.coeFn_toLp hg] with z hn h1 h2
      rw [hn, Pi.neg_apply, h2]; exact (neg_le_abs _).trans h1
  filter_upwards [hup, hlo, Lp.coeFn_neg W, MemLp.coeFn_toLp hg] with z h1 h2 hn h3
  rw [hn, Pi.neg_apply, h3] at h2; rw [h3] at h1; exact abs_le.2 ⟨by linarith, h1⟩

private lemma posCutAnti_integrable_sub {d : ℕ} {Ω : Set (Vec d)} (hΩb : Bornology.IsBounded Ω)
    (u : H01 Ω) (M : ℝ) : Integrable (fun y => posCutAnti (h01Val u y - M)) (volumeOn Ω) := by
  have : IsFiniteMeasure (volumeOn Ω) := isFiniteMeasure_volumeOn hΩb
  have hsub := (Lp.memLp (h01Val u)).sub (memLp_const M)
  refine ((by simpa [pow_two] using (hsub.integrable_mul hsub).div_const 2 :
      Integrable (fun y => (h01Val u y - M) ^ 2 / 2) (volumeOn Ω))).mono'
    ((Differentiable.continuous fun s => (hasDerivAt_posCutAnti s).differentiableAt).comp_aestronglyMeasurable
      ((Lp.aestronglyMeasurable _).sub aestronglyMeasurable_const)) ?_
  filter_upwards with y
  rw [Real.norm_eq_abs, abs_of_nonneg (posCutAnti_nonneg _)]; exact posCutAnti_le_half_sq _

private lemma posCutAnti_ae_nonpos_of_step {d : ℕ} {Ω : Set (Vec d)} {lam Cd h : ℝ}
    (hlam : 0 < lam) (hh_small : h * ((d : ℝ) * Cd ^ 2) ≤ lam) {f : Vec d → ℝ}
    (hanti : Integrable (fun y => posCutAnti (f y)) (volumeOn Ω))
    (hineq : (1 - h * (3 * (d : ℝ) * Cd ^ 2 / (4 * lam))) * ∫ y, posCutAnti (f y) ∂(volumeOn Ω) ≤ 0) :
    ∀ᵐ y ∂(volumeOn Ω), f y ≤ 0 := by
  have hcoef : 0 < 1 - h * (3 * (d : ℝ) * Cd ^ 2 / (4 * lam)) := by
    have : h * (3 * (d : ℝ) * Cd ^ 2 / (4 * lam)) = (3 / 4) * (h * ((d : ℝ) * Cd ^ 2) / lam) := by ring
    linarith [(div_le_one hlam).2 hh_small]
  have hae0 : (fun y => posCutAnti (f y)) =ᵐ[volumeOn Ω] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun _ => posCutAnti_nonneg _) hanti).1
      (le_antisymm (nonpos_of_mul_nonpos_right hineq hcoef) (integral_nonneg fun _ => posCutAnti_nonneg _))
  filter_upwards [hae0] with y hy
  by_contra hgt; push Not at hgt; rw [Pi.zero_apply] at hy; linarith [posCutAnti_pos_of_pos hgt]

private theorem rothe_step_time_upper {d : ℕ} {Ω : Set (Vec d)} (hΩ : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω) (a : CoefficientField d) (b : ℝ → Vec d → Vec d)
    (F : TimeVelocity d → ℝ) (ha : IsSmoothCoefficient a)
    (hb : ContDiff ℝ (⊤ : ℕ∞) (fun z : TimeVelocity d => b z.1 z.2)) (hF : ContDiff ℝ (⊤ : ℕ∞) F)
    {lam t Ca Cd MF h M_prev : ℝ} (hlam : 0 < lam) (hCd : 0 ≤ Cd) (hMF : 0 ≤ MF) (hMp : 0 ≤ M_prev)
    (hlo : HasLowerEllipticity lam a) (haB : ∀ y ∈ Ω, ∀ i j, |a t y i j| ≤ Ca)
    (hdB : ∀ y ∈ Ω, ∀ j, |divDrift a b t y j| ≤ Cd) (hFB : ∀ y ∈ Ω, |F (t, y)| ≤ MF)
    (hh_pos : 0 < h) (hh_small : h * ((d : ℝ) * Cd ^ 2) ≤ lam) {u_prev u_next : H01 Ω}
    (heq : ∀ v : H01 Ω, inner ℝ (h01Val u_next - h01Val u_prev) (h01Val v) +
      h * rotheBilin a b t u_next v = h * ∫ y, (-F (t, y)) * h01Val v y ∂(volumeOn Ω))
    (hprev : ∀ᵐ y ∂(volumeOn Ω), h01Val u_prev y ≤ M_prev) :
    ∀ᵐ y ∂(volumeOn Ω), h01Val u_next y ≤ M_prev + h * MF := by
  have : IsFiniteMeasure (volumeOn Ω) := isFiniteMeasure_volumeOn hΩb
  let Mk := M_prev + h * MF
  obtain ⟨v, hv1, hv2⟩ := mem_H01_posCut_sub hΩb u_next (by dsimp [Mk]; positivity : 0 ≤ Mk)
  have hanti := posCutAnti_integrable_sub hΩb u_next Mk
  have hbil := rotheBilin_posCut_lower hΩ a b ha hb hCd haB hdB hlam hlo u_next v hv1 hv2 hanti
  have hint_pc : Integrable (fun y => posCut (h01Val u_next y - Mk)) (volumeOn Ω) :=
    ((Lp.memLp (h01Val v)).integrable one_le_two).congr hv1
  have htime_lo : (∫ y, posCutAnti (h01Val u_next y - Mk) ∂(volumeOn Ω)) +
      h * MF * (∫ y, posCut (h01Val u_next y - Mk) ∂(volumeOn Ω)) ≤
      inner ℝ (h01Val u_next - h01Val u_prev) (h01Val v) := by
    rw [L2.inner_def, ← integral_const_mul, ← integral_add hanti (hint_pc.const_mul _)]
    refine integral_mono_ae (hanti.add (hint_pc.const_mul _)) (L2.integrable_inner _ _) ?_
    filter_upwards [hprev, Lp.coeFn_sub (h01Val u_next) (h01Val u_prev), hv1] with y hy hsub hv'
    simp only [hsub, hv', Pi.sub_apply, RCLike.inner_apply, conj_trivial]
    have hconv := posCutAnti_sub_le (h01Val u_prev y - M_prev) (h01Val u_next y - Mk)
    rw [show posCutAnti (h01Val u_prev y - M_prev) = 0 by rw [posCutAnti, if_pos (sub_nonpos.2 hy)], sub_zero,
      show (h01Val u_next y - Mk) - (h01Val u_prev y - M_prev) = (h01Val u_next y - h01Val u_prev y) - h * MF by dsimp [Mk]; ring] at hconv
    linarith
  have hF_mem : MemLp (fun y => -F (t, y)) 2 (volumeOn Ω) :=
    MemLp.of_bound ((hF.continuous.comp (continuous_const.prodMk continuous_id)).neg.aestronglyMeasurable) MF
      (by filter_upwards [ae_restrict_mem hΩ.measurableSet] with y hy; simpa [Real.norm_eq_abs] using hFB y hy)
  have hrhs_le : h * ∫ y, (-F (t, y)) * h01Val v y ∂(volumeOn Ω) ≤ h * MF * ∫ y, posCut (h01Val u_next y - Mk) ∂(volumeOn Ω) := by
    rw [mul_assoc]; refine mul_le_mul_of_nonneg_left ?_ hh_pos.le
    rw [← integral_const_mul]
    refine integral_mono_ae (hF_mem.integrable_mul (Lp.memLp (h01Val v))) (hint_pc.const_mul _) ?_
    filter_upwards [ae_restrict_mem hΩ.measurableSet, hv1] with y hy hv'
    change (-F (t, y)) * h01Val v y ≤ _; rw [hv']
    exact mul_le_mul_of_nonneg_right (by linarith [(abs_le.1 (hFB y hy)).1]) (posCut_nonneg _)
  have hae := posCutAnti_ae_nonpos_of_step hlam hh_small hanti (by
    have := heq v; linarith [mul_le_mul_of_nonneg_left hbil hh_pos.le])
  exact hae.mono fun y hy => by linarith

private theorem rothe_step_spatial_upper {d : ℕ} {Ω : Set (Vec d)} (hΩ : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω) (a : CoefficientField d) (b : ℝ → Vec d → Vec d)
    (F : TimeVelocity d → ℝ) (ha : IsSmoothCoefficient a)
    (hb : ContDiff ℝ (⊤ : ℕ∞) (fun z : TimeVelocity d => b z.1 z.2)) (hF : ContDiff ℝ (⊤ : ℕ∞) F)
    {lam t Ca Cd MF h : ℝ} (hlam : 0 < lam) (hCa : 0 ≤ Ca) (hCd : 0 ≤ Cd)
    (hlo : HasLowerEllipticity lam a) (haB : ∀ y ∈ Ω, ∀ i j, |a t y i j| ≤ Ca)
    (hdB : ∀ y ∈ Ω, ∀ j, |divDrift a b t y j| ≤ Cd) (hFB : ∀ y ∈ Ω, |F (t, y)| ≤ MF)
    (hh_pos : 0 < h) (hh_small : h * ((d : ℝ) * Cd ^ 2) ≤ lam)
    (q : Vec d → ℝ) (hq : ContDiff ℝ (⊤ : ℕ∞) q) (Q : H01 Ω)
    (hQ1 : (h01Val Q : Vec d → ℝ) =ᵐ[volumeOn Ω] q)
    (hQ2 : (h01Grad Q : Vec d → EuclideanSpace ℝ (Fin d)) =ᵐ[volumeOn Ω] fun y => WithLp.toLp 2 (classicalGradient q y))
    (hq_op : ∀ y ∈ Ω, scalarParabolicZeroOrderOperator a b (fun _ _ => 0) (fun p => q p.2) (t, y) ≤ -MF)
    {u_prev u_next : H01 Ω}
    (heq : ∀ v : H01 Ω, inner ℝ (h01Val u_next - h01Val u_prev) (h01Val v) +
      h * rotheBilin a b t u_next v = h * ∫ y, (-F (t, y)) * h01Val v y ∂(volumeOn Ω))
    (hprev : ∀ᵐ y ∂(volumeOn Ω), h01Val u_prev y ≤ q y) :
    ∀ᵐ y ∂(volumeOn Ω), h01Val u_next y ≤ q y := by
  have : IsFiniteMeasure (volumeOn Ω) := isFiniteMeasure_volumeOn hΩb
  let w : H01 Ω := u_next - Q
  obtain ⟨v, hv1, hv2⟩ := mem_H01_posCut_sub hΩb w (le_refl (0 : ℝ))
  have hanti := posCutAnti_integrable_sub hΩb w 0
  have hbil_w := rotheBilin_posCut_lower hΩ a b ha hb hCd haB hdB hlam hlo w v hv1 hv2 hanti
  have hbil_Q := rotheBilin_barrier_eq hΩ a b ha hb hCa hCd haB hdB hΩb q hq Q hQ2 v
  have hbil_split : rotheBilin a b t u_next v = rotheBilin a b t w v + rotheBilin a b t Q v := by
    have := rotheBilin_add_left hΩ a b ha hb haB hdB w Q v; rwa [sub_add_cancel] at this
  have hw_coe : (h01Val w : Vec d → ℝ) =ᵐ[volumeOn Ω] fun y => h01Val u_next y - q y := by
    filter_upwards [Lp.coeFn_sub (h01Val u_next) (h01Val Q), hQ1] with y hsub hq1
    change (WithLp.ofLp (u_next.1 - Q.1)).1 y = _; rw [WithLp.ofLp_sub, Prod.fst_sub, hsub, Pi.sub_apply, hq1]
  have htime_lo : ∫ y, posCutAnti (h01Val w y - 0) ∂(volumeOn Ω) ≤
      inner ℝ (h01Val u_next - h01Val u_prev) (h01Val v) := by
    rw [L2.inner_def]; refine integral_mono_ae hanti (L2.integrable_inner _ _) ?_
    filter_upwards [Lp.coeFn_sub (h01Val u_next) (h01Val u_prev), hv1, hw_coe, hprev] with y hsub hv' hw' hp
    simp only [hsub, hv', Pi.sub_apply, RCLike.inner_apply, conj_trivial, sub_zero]
    have hconv := posCutAnti_sub_le (h01Val u_prev y - q y) (h01Val w y)
    rw [show posCutAnti (h01Val u_prev y - q y) = 0 by rw [posCutAnti, if_pos (sub_nonpos.2 hp)], sub_zero,
      show h01Val w y - (h01Val u_prev y - q y) = h01Val u_next y - h01Val u_prev y by rw [hw']; ring] at hconv
    linarith
  have hF_mem : MemLp (fun y => -F (t, y)) 2 (volumeOn Ω) :=
    MemLp.of_bound ((hF.continuous.comp (continuous_const.prodMk continuous_id)).neg.aestronglyMeasurable) MF
      (by filter_upwards [ae_restrict_mem hΩ.measurableSet] with y hy; simpa [Real.norm_eq_abs] using hFB y hy)
  have hLq_mem : MemLp (fun y => -scalarParabolicZeroOrderOperator a b (fun _ _ => 0) (fun p => q p.2) (t, y)) 2 (volumeOn Ω) := by
    have hcg : ContDiff ℝ 1 (classicalGradient q) := contDiff_pi.2 fun j => (hq.fderiv_right (m := (1 : ℕ∞)) (by simp)).clm_apply contDiff_const
    have hcont : Continuous (fun y => -scalarParabolicZeroOrderOperator a b (fun _ _ => 0) (fun p => q p.2) (t, y)) := by
      rw [show (fun y => -scalarParabolicZeroOrderOperator a b (fun _ _ => 0) (fun p => q p.2) (t, y)) =
        fun y => -(∑ i : Fin d, ∑ j : Fin d, a t y i j * (fderiv ℝ (classicalGradient q) y (basisVec i)) j +
          ∑ j : Fin d, b t y j * classicalGradient q y j) from funext fun y => by
        simp only [scalarParabolicZeroOrderOperator, scalarParabolicOperator, matrixContraction, vecDot,
          scalarSpatialHessian, scalarSpatialGradient, scalarTimeDerivative, deriv_const, zero_add, zero_mul, add_zero]]
      exact ((continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
        (cd_a_t ha t i j).continuous.mul ((continuous_apply j).comp ((hcg.continuous_fderiv one_ne_zero).clm_apply continuous_const))).add
        (continuous_finsetSum _ fun j _ => (cd_b_t hb t j).continuous.mul ((continuous_apply j).comp hcg.continuous))).neg
    obtain ⟨C, hC⟩ := hΩb.isCompact_closure.exists_bound_of_continuousOn hcont.continuousOn
    exact MemLp.of_bound hcont.aestronglyMeasurable C
      (by filter_upwards [ae_restrict_mem hΩ.measurableSet] with y hy; exact hC y (subset_closure hy))
  have hrhs_le : ∫ y, (-F (t, y)) * h01Val v y ∂(volumeOn Ω) ≤
      ∫ y, (-scalarParabolicZeroOrderOperator a b (fun _ _ => 0) (fun p => q p.2) (t, y)) * h01Val v y ∂(volumeOn Ω) := by
    refine integral_mono_ae (hF_mem.integrable_mul (Lp.memLp (h01Val v))) (hLq_mem.integrable_mul (Lp.memLp (h01Val v))) ?_
    filter_upwards [ae_restrict_mem hΩ.measurableSet, hv1] with y hy hv'
    change (-F (t, y)) * h01Val v y ≤ (-scalarParabolicZeroOrderOperator a b (fun _ _ => 0) (fun p => q p.2) (t, y)) * h01Val v y
    rw [hv']; exact mul_le_mul_of_nonneg_right (by linarith [(abs_le.1 (hFB y hy)).1, hq_op y hy]) (posCut_nonneg _)
  have hae := posCutAnti_ae_nonpos_of_step hlam hh_small hanti (by
    have hstep := heq v; rw [hbil_split, hbil_Q] at hstep
    linarith [mul_le_mul_of_nonneg_left hbil_w hh_pos.le, mul_le_mul_of_nonneg_left hrhs_le hh_pos.le])
  filter_upwards [hae, hw_coe] with y hy hw'; linarith

private lemma fderiv_tvEquivVec_spatial {d : ℕ} {G : Vec (d + 1) → ℝ} {t : ℝ} {y : Vec d}
    (hG : DifferentiableAt ℝ G (tvEquivVec d (t, y))) (i : Fin d) :
    fderiv ℝ (fun w => G (tvEquivVec d (t, w))) y (basisVec i) = fderiv ℝ G (tvEquivVec d (t, y)) (basisVec i.succ) := by
  have h1 : HasFDerivAt (fun w : Vec d => tvEquivVec d (t, w))
      ((tvEquivVec d).toContinuousLinearMap.comp (ContinuousLinearMap.inr ℝ ℝ (Vec d))) y :=
    (tvEquivVec d).hasFDerivAt.comp y (by simpa [ContinuousLinearMap.inr] using (hasFDerivAt_const t y).prodMk (hasFDerivAt_id y))
  have hc := (hG.hasFDerivAt.comp y h1).fderiv
  change fderiv ℝ (fun w => G (tvEquivVec d (t, w))) y = _ at hc
  rw [hc]; simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply]
  congr 1; ext k; refine Fin.cases (by simp [basisVec]) (fun j => by by_cases h : j = i <;> simp [basisVec, h]) k

private lemma deriv_tvEquivVec_time {d : ℕ} {G : Vec (d + 1) → ℝ} {t : ℝ} {y : Vec d}
    (hG : DifferentiableAt ℝ G (tvEquivVec d (t, y))) :
    deriv (fun s => G (tvEquivVec d (s, y))) t = fderiv ℝ G (tvEquivVec d (t, y)) (basisVec 0) := by
  have htv : tvEquivVec d (1, 0) = basisVec 0 := by ext k; refine Fin.cases (by simp [basisVec]) (fun _ => by simp [basisVec]) k
  have h1 : HasDerivAt (fun s : ℝ => tvEquivVec d (s, y)) (basisVec 0) t := by
    rw [← htv]; exact (tvEquivVec d).hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hasDerivAt_const t y))
  exact (hG.hasFDerivAt.comp_hasDerivAt t h1).deriv

private lemma exists_time_lipschitz_of_cc1 {d : ℕ} {g : TimeVelocity d → ℝ}
    (hg : ContDiff ℝ 1 g) (hgc : HasCompactSupport g) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ t₁ t₂ : ℝ, ∀ y : Vec d, |g (t₁, y) - g (t₂, y)| ≤ L * |t₁ - t₂| := by
  have hsupp : HasCompactSupport (fun z => ‖fderiv ℝ g z‖) :=
    HasCompactSupport.of_support_subset_isCompact hgc.isCompact fun z hz => by
      by_contra hnot
      have hev : g =ᶠ[nhds z] 0 := by
        filter_upwards [(isClosed_tsupport g).isOpen_compl.mem_nhds hnot] with w hw
        exact image_eq_zero_of_notMem_tsupport hw
      exact hz (by simp [hev.fderiv_eq])
  obtain ⟨L0, hL0⟩ := hsupp.exists_bound_of_continuous (hg.continuous_fderiv one_ne_zero).norm
  refine ⟨max L0 0, le_max_right _ _, fun t₁ t₂ y => ?_⟩
  have hbd : ∀ z ∈ (Set.univ : Set (TimeVelocity d)), ‖fderiv ℝ g z‖ ≤ max L0 0 := fun z _ => by
    have h1 := hL0 z; rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at h1; exact h1.trans (le_max_left _ _)
  have hmvt := Convex.norm_image_sub_le_of_norm_fderiv_le (fun z _ => hg.differentiable one_ne_zero z) hbd
    convex_univ (Set.mem_univ (t₂, y)) (Set.mem_univ (t₁, y))
  have hdist : ‖(t₁, y) - (t₂, y)‖ = |t₁ - t₂| := by
    rw [Prod.mk_sub_mk, sub_self, Prod.norm_def, norm_zero, Real.norm_eq_abs, max_eq_left (abs_nonneg _)]
  rw [Real.norm_eq_abs, hdist] at hmvt; exact hmvt

private lemma partition_Ioc_props {a₀ r₁ : ℝ} (ha₀r₁ : a₀ < r₁) {N : ℕ} (hN : 0 < N) :
    let h := (r₁ - a₀) / (N : ℝ)
    let t : ℕ → ℝ := fun k => r₁ - (k : ℝ) * h
    (Ioc a₀ r₁ = ⋃ k ∈ Finset.Icc 1 N, Ioc (t k) (t (k - 1))) ∧
    Set.PairwiseDisjoint (Finset.Icc 1 N : Set ℕ) (fun k => Ioc (t k) (t (k - 1))) ∧
    (∀ s ∈ Ioo a₀ r₁, ∃ k ∈ Finset.Icc 1 N, s ∈ Ioc (t k) (t (k - 1)) ∧
      ∀ j ∈ Finset.Icc 1 N, s ∈ Ioc (t j) (t (j - 1)) → j = k) := by
  intro h t
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 hN
  have hh_pos : 0 < h := div_pos (sub_pos.2 ha₀r₁) hN_pos
  have hNh : (N : ℝ) * h = r₁ - a₀ := mul_div_cancel₀ _ hN_pos.ne'
  have hdisj : Set.PairwiseDisjoint (Finset.Icc 1 N : Set ℕ) (fun k => Ioc (t k) (t (k - 1))) := by
    intro j hj k hk hne; rw [Finset.mem_coe, Finset.mem_Icc] at hj hk; rw [Function.onFun, Set.disjoint_left]
    intro s hsj hsk; rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : (j : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := Nat.cast_le.2 (by omega)
      have : t (k - 1) ≤ t j := by dsimp [t]; nlinarith
      linarith [hsj.1, hsk.2]
    · have : (k : ℝ) ≤ ((j - 1 : ℕ) : ℝ) := Nat.cast_le.2 (by omega)
      have : t (j - 1) ≤ t k := by dsimp [t]; nlinarith
      linarith [hsk.1, hsj.2]
  have hex : ∀ s ∈ Ioc a₀ r₁, ∃ k ∈ Finset.Icc 1 N, s ∈ Ioc (t k) (t (k - 1)) := fun s ⟨hs1, hs2⟩ => by
    let m := Nat.floor ((r₁ - s) / h)
    have hpos : 0 ≤ (r₁ - s) / h := div_nonneg (sub_nonneg.2 hs2) hh_pos.le
    have hmN : m < N := (Nat.floor_lt hpos).2 (by rw [div_lt_iff₀ hh_pos]; linarith)
    refine ⟨m + 1, Finset.mem_Icc.2 ⟨by omega, by omega⟩, ?_, ?_⟩
    · dsimp [t]; have := (div_lt_iff₀ hh_pos).1 (by push_cast; exact Nat.lt_floor_add_one ((r₁ - s) / h))
      push_cast at this ⊢; linarith
    · dsimp [t]; have := (le_div_iff₀ hh_pos).1 (Nat.floor_le hpos); linarith
  refine ⟨?_, hdisj, fun s hs => ?_⟩
  · ext s; simp only [Set.mem_iUnion, Finset.mem_Icc]
    refine ⟨fun hs => by obtain ⟨k, hk, hsk⟩ := hex s hs; exact ⟨k, Finset.mem_Icc.1 hk, hsk⟩, ?_⟩
    rintro ⟨k, ⟨hk1, hkN⟩, hs1, hs2⟩
    have : (k : ℝ) * h ≤ (N : ℝ) * h := mul_le_mul_of_nonneg_right (Nat.cast_le.2 hkN) hh_pos.le
    dsimp [t] at hs1 hs2; exact ⟨by linarith, by nlinarith [Nat.cast_nonneg (α := ℝ) (k - 1)]⟩
  · obtain ⟨k, hk, hsk⟩ := hex s ⟨hs.1, hs.2.le⟩
    exact ⟨k, hk, hsk, fun j hj hsj => by_contra fun hne => Set.disjoint_left.1 (hdisj hj hk hne) hsj hsk⟩

private def adjS {d : ℕ} (a : CoefficientField d) (b : ℝ → Vec d → Vec d)
    (φ : Vec (d + 1) → ℝ) (z : TimeVelocity d) : ℝ :=
  (∑ j : Fin d, fderiv ℝ (fun q => ∑ i : Fin d, fderiv ℝ (fun w => a ((tvEquivVec d).symm w).1 ((tvEquivVec d).symm w).2 i j * φ w) q (basisVec i.succ)) (tvEquivVec d z) (basisVec j.succ)) -
  ∑ j : Fin d, fderiv ℝ (fun q => b ((tvEquivVec d).symm q).1 ((tvEquivVec d).symm q).2 j * φ q) (tvEquivVec d z) (basisVec j.succ)

private lemma adjΦ_props {d : ℕ} {Ω : Set (Vec d)} (hΩ : IsOpen Ω)
    (a : CoefficientField d) (b : ℝ → Vec d → Vec d)
    (ha : IsSmoothCoefficient a) (hb : ContDiff ℝ (⊤ : ℕ∞) (fun z : TimeVelocity d => b z.1 z.2))
    {a₀ r₁ lam : ℝ} (hlam : 0 < lam) (hlo : HasLowerEllipticity lam a)
    (φ : Vec (d + 1) → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hφc : HasCompactSupport φ)
    (hφs : tsupport φ ⊆ (tvEquivVec d).symm ⁻¹' (Ioo a₀ r₁ ×ˢ Ω)) :
    ContDiff ℝ (⊤ : ℕ∞) (fun z : TimeVelocity d => fderiv ℝ φ (tvEquivVec d z) (basisVec 0)) ∧
    HasCompactSupport (fun z : TimeVelocity d => fderiv ℝ φ (tvEquivVec d z) (basisVec 0)) ∧
    ContDiff ℝ (⊤ : ℕ∞) (adjS a b φ) ∧ HasCompactSupport (adjS a b φ) ∧
    (∀ z, KineticAleksandrov.hormanderAdjointTest (parabolicHormanderFields (fun z => a z.1 z.2) (fun z => b z.1 z.2)) (fun _ => 0) φ (tvEquivVec d z) =
      -fderiv ℝ φ (tvEquivVec d z) (basisVec 0) + adjS a b φ z) ∧
    (∀ t y, adjS a b φ (t, y) =
      (∑ j : Fin d, fderiv ℝ (fun w => ∑ i : Fin d, fderiv ℝ (fun z => a t z i j * φ (tvEquivVec d (t, z))) w (basisVec i)) y (basisVec j)) -
      ∑ j : Fin d, fderiv ℝ (fun w => b t w j * φ (tvEquivVec d (t, w))) y (basisVec j)) ∧
    Continuous (fun z : TimeVelocity d => KineticAleksandrov.hormanderAdjointTest (parabolicHormanderFields (fun z => a z.1 z.2) (fun z => b z.1 z.2)) (fun _ => 0) φ (tvEquivVec d z)) ∧
    HasCompactSupport (fun z : TimeVelocity d => KineticAleksandrov.hormanderAdjointTest (parabolicHormanderFields (fun z => a z.1 z.2) (fun z => b z.1 z.2)) (fun _ => 0) φ (tvEquivVec d z)) := by
  let D := Ioo a₀ r₁ ×ˢ Ω
  have hD : IsOpen D := isOpen_Ioo.prod hΩ
  have hdt_cd : ContDiff ℝ (⊤ : ℕ∞) (fun z : TimeVelocity d => fderiv ℝ φ (tvEquivVec d z) (basisVec 0)) :=
    ((hφ.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiff_const).comp (tvEquivVec d).contDiff
  have hdt_supp : HasCompactSupport (fun z : TimeVelocity d => fderiv ℝ φ (tvEquivVec d z) (basisVec 0)) :=
    (hφc.fderiv_apply (𝕜 := ℝ) (basisVec 0)).comp_homeomorph (tvEquivVec d).toHomeomorph
  have ha1 : ∀ i j : Fin d, ContDiff ℝ (⊤ : ℕ∞) (fun w => a ((tvEquivVec d).symm w).1 ((tvEquivVec d).symm w).2 i j * φ w) := fun i j =>
    ((cd_a ha i j).comp (tvEquivVec d).symm.contDiff).mul hφ
  have hb1 : ∀ j : Fin d, ContDiff ℝ (⊤ : ℕ∞) (fun q => b ((tvEquivVec d).symm q).1 ((tvEquivVec d).symm q).2 j * φ q) := fun j =>
    ((cd_b hb j).comp (tvEquivVec d).symm.contDiff).mul hφ
  have hS_cd : ContDiff ℝ (⊤ : ℕ∞) (adjS a b φ) :=
    ((ContDiff.sum fun j _ => (((ContDiff.sum fun i _ => ((ha1 i j).fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiff_const).fderiv_right
      (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiff_const)).sub
      (ContDiff.sum fun j _ => ((hb1 j).fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiff_const)).comp (tvEquivVec d).contDiff
  have hS_zero : ∀ z, tvEquivVec d z ∉ tsupport φ → adjS a b φ z = 0 := fun z hnot => by
    have hts_a : ∀ i j, tsupport (fun q => fderiv ℝ (fun w => a ((tvEquivVec d).symm w).1 ((tvEquivVec d).symm w).2 i j * φ w) q (basisVec i.succ)) ⊆ tsupport φ :=
      fun i j => (tsupport_fderiv_apply_subset ℝ (basisVec i.succ)).trans tsupport_mul_subset_right
    have hs1 : ∀ j, fderiv ℝ (fun q => ∑ i : Fin d, fderiv ℝ (fun w => a ((tvEquivVec d).symm w).1 ((tvEquivVec d).symm w).2 i j * φ w) q (basisVec i.succ)) (tvEquivVec d z) (basisVec j.succ) = 0 := fun j => by
      apply image_eq_zero_of_notMem_tsupport (f := fun x => fderiv ℝ (fun q => ∑ i : Fin d, fderiv ℝ (fun w => a ((tvEquivVec d).symm w).1 ((tvEquivVec d).symm w).2 i j * φ w) q (basisVec i.succ)) x (basisVec j.succ))
      intro hm
      have h1 := tsupport_fderiv_apply_subset ℝ (basisVec j.succ) hm
      exact hnot (closure_minimal (fun q hq => by
        by_contra hn; exact hq (Finset.sum_eq_zero fun i _ =>
          image_eq_zero_of_notMem_tsupport (f := fun r => fderiv ℝ (fun w => a ((tvEquivVec d).symm w).1 ((tvEquivVec d).symm w).2 i j * φ w) r (basisVec i.succ))
            fun hi => hn (hts_a i j hi)))
        (isClosed_tsupport φ) h1)
    have hs2 : ∀ j, fderiv ℝ (fun q => b ((tvEquivVec d).symm q).1 ((tvEquivVec d).symm q).2 j * φ q) (tvEquivVec d z) (basisVec j.succ) = 0 := fun j =>
      image_eq_zero_of_notMem_tsupport (f := fun x => fderiv ℝ (fun q => b ((tvEquivVec d).symm q).1 ((tvEquivVec d).symm q).2 j * φ q) x (basisVec j.succ))
        fun hm => hnot ((tsupport_fderiv_apply_subset ℝ (basisVec j.succ)).trans tsupport_mul_subset_right hm)
    simp only [adjS, hs1, hs2, Finset.sum_const_zero, sub_self]
  have hS_supp : HasCompactSupport (adjS a b φ) :=
    HasCompactSupport.of_support_subset_isCompact (hφc.comp_homeomorph (tvEquivVec d).toHomeomorph).isCompact fun z hz => by
      by_contra hnot
      exact hz (hS_zero z fun h => hnot (by rw [tsupport_comp_eq_preimage φ (tvEquivVec d).toHomeomorph]; exact h))
  have hadj_eq : ∀ z, KineticAleksandrov.hormanderAdjointTest (parabolicHormanderFields (fun z => a z.1 z.2) (fun z => b z.1 z.2)) (fun _ => 0) φ (tvEquivVec d z) =
      -fderiv ℝ φ (tvEquivVec d z) (basisVec 0) + adjS a b φ z := fun z => by
    by_cases hz : z ∈ D
    · have h := hormanderAdjointTest_parabolic_eq hD hlam (fun i j => (cd_a ha i j).contDiffOn) (fun j => (cd_b hb j).contDiffOn)
        (c := fun _ => 0) (fun w _ => hlo w.1 w.2) φ hφ (show tvEquivVec d z ∈ (tvEquivVec d).symm ⁻¹' D by simpa using hz)
      simpa only [adjS, zero_mul, add_zero, sub_eq_add_neg, add_assoc] using h
    · have hnot : tvEquivVec d z ∉ tsupport φ := fun h => hz (by have hm := hφs h; exact ⟨by simpa using hm.1, by simpa using hm.2⟩)
      rw [hormanderAdjointTest_eq_zero_of_notMem_tsupport _ _ φ hnot,
        show fderiv ℝ φ (tvEquivVec d z) (basisVec 0) = 0 from image_eq_zero_of_notMem_tsupport
          (f := fun w => fderiv ℝ φ w (basisVec 0)) fun h => hnot (tsupport_fderiv_apply_subset ℝ (basisVec 0) h),
        hS_zero z hnot]; ring
  have hS_slice : ∀ t y, adjS a b φ (t, y) =
      (∑ j : Fin d, fderiv ℝ (fun w => ∑ i : Fin d, fderiv ℝ (fun z => a t z i j * φ (tvEquivVec d (t, z))) w (basisVec i)) y (basisVec j)) -
      ∑ j : Fin d, fderiv ℝ (fun w => b t w j * φ (tvEquivVec d (t, w))) y (basisVec j) := fun t y => by
    dsimp only [adjS]; congr 1
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [show (fun w => ∑ i : Fin d, fderiv ℝ (fun z => a t z i j * φ (tvEquivVec d (t, z))) w (basisVec i)) =
          fun w => (fun q => ∑ i : Fin d, fderiv ℝ (fun z => a ((tvEquivVec d).symm z).1 ((tvEquivVec d).symm z).2 i j * φ z) q (basisVec i.succ))
            (tvEquivVec d (t, w)) from funext fun w => Finset.sum_congr rfl fun i _ =>
        by simpa using fderiv_tvEquivVec_spatial ((ha1 i j).differentiable (by simp) _) i]
      exact (fderiv_tvEquivVec_spatial ((ContDiff.sum (n := (1 : ℕ∞)) fun i _ =>
        ((ha1 i j).fderiv_right (m := (1 : ℕ∞)) (by simp)).clm_apply contDiff_const).differentiable one_ne_zero _) j).symm
    · refine Finset.sum_congr rfl fun j _ => by simpa using (fderiv_tvEquivVec_spatial ((hb1 j).differentiable (by simp) _) j).symm
  have hadj_cont : Continuous (fun z : TimeVelocity d => KineticAleksandrov.hormanderAdjointTest (parabolicHormanderFields (fun z => a z.1 z.2) (fun z => b z.1 z.2)) (fun _ => 0) φ (tvEquivVec d z)) := by
    rw [funext hadj_eq]; exact hdt_cd.continuous.neg.add hS_cd.continuous
  have hadj_supp : HasCompactSupport (fun z : TimeVelocity d => KineticAleksandrov.hormanderAdjointTest (parabolicHormanderFields (fun z => a z.1 z.2) (fun z => b z.1 z.2)) (fun _ => 0) φ (tvEquivVec d z)) :=
    HasCompactSupport.of_support_subset_isCompact (hφc.comp_homeomorph (tvEquivVec d).toHomeomorph).isCompact fun z hz => by
      by_contra hnot
      exact hz (hormanderAdjointTest_eq_zero_of_notMem_tsupport _ _ φ fun h => hnot (by
        rw [tsupport_comp_eq_preimage φ (tvEquivVec d).toHomeomorph]; exact h))
  exact ⟨hdt_cd, hdt_supp, hS_cd, hS_supp, hadj_eq, hS_slice, hadj_cont, hadj_supp⟩

private theorem exists_rothe_seq {d : ℕ} {Ω : Set (Vec d)} (hΩ : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω) (a : CoefficientField d) (b : ℝ → Vec d → Vec d)
    (F : TimeVelocity d → ℝ) (ha : IsSmoothCoefficient a)
    (hb : ContDiff ℝ (⊤ : ℕ∞) (fun z : TimeVelocity d => b z.1 z.2)) (hF : ContDiff ℝ (⊤ : ℕ∞) F)
    {a₀ r₁ lam Ca Cd MF : ℝ} (ha₀r₁ : a₀ < r₁) (hlam : 0 < lam) (hCa : 0 ≤ Ca) (hCd : 0 ≤ Cd) (hMF : 0 ≤ MF)
    (hlo : HasLowerEllipticity lam a)
    (haB : ∀ t ∈ Icc a₀ r₁, ∀ y ∈ Ω, ∀ i j, |a t y i j| ≤ Ca)
    (hdB : ∀ t ∈ Icc a₀ r₁, ∀ y ∈ Ω, ∀ j, |divDrift a b t y j| ≤ Cd)
    (hFB : ∀ t ∈ Icc a₀ r₁, ∀ y ∈ Ω, |F (t, y)| ≤ MF)
    (q : Vec d → ℝ) (hq : ContDiff ℝ (⊤ : ℕ∞) q) (hq_pos : ∀ y ∈ Ω, 0 < q y) (Q : H01 Ω)
    (hQ1 : (h01Val Q : Vec d → ℝ) =ᵐ[volumeOn Ω] q)
    (hQ2 : (h01Grad Q : Vec d → EuclideanSpace ℝ (Fin d)) =ᵐ[volumeOn Ω] fun y => WithLp.toLp 2 (classicalGradient q y))
    (hq_op : ∀ t ∈ Icc a₀ r₁, ∀ y ∈ Ω,
      scalarParabolicZeroOrderOperator a b (fun _ _ => 0) (fun p => q p.2) (t, y) ≤ -MF)
    {N : ℕ} (hN : 0 < N) (hh_small : ((r₁ - a₀) / (N : ℝ)) * ((d : ℝ) * Cd ^ 2) ≤ lam) :
    let h := (r₁ - a₀) / (N : ℝ)
    ∃ u : ℕ → H01 Ω, u 0 = 0 ∧
      (∀ k, 1 ≤ k → k ≤ N → ∀ v : H01 Ω,
        inner ℝ (h01Val (u k) - h01Val (u (k - 1))) (h01Val v) +
          h * rotheBilin a b (r₁ - (k : ℝ) * h) (u k) v =
          h * ∫ y, (-F (r₁ - (k : ℝ) * h, y)) * h01Val v y ∂(volumeOn Ω)) ∧
      (∀ k ≤ N, ∀ᵐ y ∂(volumeOn Ω), |h01Val (u k) y| ≤ (k : ℝ) * h * MF) ∧
      (∀ k ≤ N, ∀ᵐ y ∂(volumeOn Ω), |h01Val (u k) y| ≤ q y) := by
  intro h
  have hh_pos : 0 < h := div_pos (sub_pos.2 ha₀r₁) (Nat.cast_pos.2 hN)
  have ht_mem : ∀ k ≤ N, r₁ - (k : ℝ) * h ∈ Icc a₀ r₁ := fun k hk => by
    have : (k : ℝ) * h ≤ r₁ - a₀ := by
      calc (k : ℝ) * h ≤ (N : ℝ) * ((r₁ - a₀) / (N : ℝ)) := mul_le_mul_of_nonneg_right (Nat.cast_le.2 hk) hh_pos.le
        _ = r₁ - a₀ := mul_div_cancel₀ _ (Nat.cast_pos.2 hN).ne'
    exact ⟨by linarith, by nlinarith [Nat.cast_nonneg (α := ℝ) k]⟩
  have hstep_ex : ∀ (k : ℕ) (u_prev : H01 Ω), ∃ u_next : H01 Ω, k + 1 ≤ N → ∀ v : H01 Ω,
      inner ℝ (h01Val u_next - h01Val u_prev) (h01Val v) + h * rotheBilin a b (r₁ - ((k + 1 : ℕ) : ℝ) * h) u_next v =
        h * ∫ y, (-F (r₁ - ((k + 1 : ℕ) : ℝ) * h, y)) * h01Val v y ∂(volumeOn Ω) := fun k u_prev => by
    by_cases hk : k + 1 ≤ N
    · obtain ⟨un, hun⟩ := exists_rothe_step hΩ a b ha hb hCa hCd (haB _ (ht_mem (k + 1) hk)) (hdB _ (ht_mem (k + 1) hk))
        hΩb F hF hlam hlo (hFB _ (ht_mem (k + 1) hk)) hh_pos hh_small u_prev
      exact ⟨un, fun _ => hun⟩
    · exact ⟨0, fun h' => absurd h' hk⟩
  choose stepFn hstepFn using hstep_ex
  let u : ℕ → H01 Ω := Nat.rec 0 stepFn
  have hu_eq : ∀ k, 1 ≤ k → k ≤ N → ∀ v : H01 Ω,
      inner ℝ (h01Val (u k) - h01Val (u (k - 1))) (h01Val v) + h * rotheBilin a b (r₁ - (k : ℝ) * h) (u k) v =
        h * ∫ y, (-F (r₁ - (k : ℝ) * h, y)) * h01Val v y ∂(volumeOn Ω) := fun k hk1 hkN v => by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0); exact hstepFn m (u m) hkN v
  have hneg_eq : ∀ k, 1 ≤ k → k ≤ N → ∀ v : H01 Ω,
      inner ℝ (h01Val (-u k) - h01Val (-u (k - 1))) (h01Val v) + h * rotheBilin a b (r₁ - (k : ℝ) * h) (-u k) v =
        h * ∫ y, (-((-F) (r₁ - (k : ℝ) * h, y))) * h01Val v y ∂(volumeOn Ω) := fun k hk1 hkN v => by
    have h0 := hu_eq k hk1 hkN (-v)
    have hbil_neg : rotheBilin a b (r₁ - (k : ℝ) * h) (-u k) v = rotheBilin a b (r₁ - (k : ℝ) * h) (u k) (-v) := by
      have h1 := rotheBilin_smul_left hΩ a b ha hb (haB _ (ht_mem k hkN)) (hdB _ (ht_mem k hkN)) (-1 : ℝ) (u k) v
      have h2 := rotheBilin_smul_right hΩ a b ha hb (haB _ (ht_mem k hkN)) (hdB _ (ht_mem k hkN)) (-1 : ℝ) (u k) v
      simp only [neg_one_smul] at h1 h2; linarith
    have hrhs_neg : ∫ y, (-F (r₁ - (k : ℝ) * h, y)) * h01Val (-v) y ∂(volumeOn Ω) =
        ∫ y, (-((-F) (r₁ - (k : ℝ) * h, y))) * h01Val v y ∂(volumeOn Ω) := by
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_neg (h01Val v)] with y hvv
      have : h01Val (-v) y = -h01Val v y := by change (WithLp.ofLp (-v.1)).1 y = _; rw [WithLp.ofLp_neg, Prod.fst_neg, hvv]; rfl
      simp only [this, Pi.neg_apply]; ring
    have hinner_neg : inner ℝ (h01Val (-u k) - h01Val (-u (k - 1))) (h01Val v) =
        inner ℝ (h01Val (u k) - h01Val (u (k - 1))) (h01Val (-v)) := by
      change inner ℝ (-h01Val (u k) - -h01Val (u (k - 1))) (h01Val v) = inner ℝ _ (-h01Val v)
      rw [show -h01Val (u k) - -h01Val (u (k - 1)) = -(h01Val (u k) - h01Val (u (k - 1))) by abel, inner_neg_left, inner_neg_right]
    rw [hinner_neg, hbil_neg, ← hrhs_neg]; exact h0
  have hup_both : ∀ (w : ℕ → H01 Ω) (G : TimeVelocity d → ℝ), w 0 = 0 → ContDiff ℝ (⊤ : ℕ∞) G →
      (∀ t ∈ Icc a₀ r₁, ∀ y ∈ Ω, |G (t, y)| ≤ MF) →
      (∀ k, 1 ≤ k → k ≤ N → ∀ v : H01 Ω, inner ℝ (h01Val (w k) - h01Val (w (k - 1))) (h01Val v) +
        h * rotheBilin a b (r₁ - (k : ℝ) * h) (w k) v = h * ∫ y, (-G (r₁ - (k : ℝ) * h, y)) * h01Val v y ∂(volumeOn Ω)) →
      (∀ k ≤ N, ∀ᵐ y ∂(volumeOn Ω), h01Val (w k) y ≤ (k : ℝ) * h * MF) ∧
      (∀ k ≤ N, ∀ᵐ y ∂(volumeOn Ω), h01Val (w k) y ≤ q y) := fun w G hw0 hG hGB hw_eq => by
    refine ⟨?_, ?_⟩
    · intro k; induction k with
      | zero => intro _; filter_upwards [Lp.coeFn_zero ℝ 2 (volumeOn Ω)] with y hy; rw [hw0]; change (0 : RScal Ω) y ≤ _; rw [hy]; simp
      | succ m ih =>
        intro hm; have ht := ht_mem (m + 1) hm
        filter_upwards [rothe_step_time_upper hΩ hΩb a b G ha hb hG hlam hCd hMF (by positivity) hlo
          (haB _ ht) (hdB _ ht) (hGB _ ht) hh_pos hh_small (hw_eq (m + 1) (Nat.succ_pos m) hm) (ih (Nat.le_of_succ_le hm))] with y hy
        push_cast; linarith
    · intro k; induction k with
      | zero =>
        intro _; filter_upwards [ae_restrict_mem hΩ.measurableSet, Lp.coeFn_zero ℝ 2 (volumeOn Ω)] with y hy h0
        rw [hw0]; change (0 : RScal Ω) y ≤ q y; rw [h0]; exact (hq_pos y hy).le
      | succ m ih =>
        intro hm; have ht := ht_mem (m + 1) hm
        exact rothe_step_spatial_upper hΩ hΩb a b G ha hb hG hlam hCa hCd hlo (haB _ ht) (hdB _ ht) (hGB _ ht)
          hh_pos hh_small q hq Q hQ1 hQ2 (hq_op _ ht) (hw_eq (m + 1) (Nat.succ_pos m) hm) (ih (Nat.le_of_succ_le hm))
  have ⟨ht1, hs1⟩ := hup_both u F rfl hF hFB hu_eq
  have ⟨ht2, hs2⟩ := hup_both (fun k => -u k) (-F) (by show -u 0 = 0; simp [u]) hF.neg
    (fun t ht y hy => by simpa using hFB t ht y hy) hneg_eq
  refine ⟨u, rfl, hu_eq, fun k hk => ?_, fun k hk => ?_⟩
  · filter_upwards [ht1 k hk, ht2 k hk, Lp.coeFn_neg (h01Val (u k))] with y h1 h2 hn
    have hnv : h01Val (-u k) y = -h01Val (u k) y := by change (WithLp.ofLp (-(u k).1)).1 y = _; rw [WithLp.ofLp_neg, Prod.fst_neg, hn]; rfl
    rw [hnv] at h2; exact abs_le.2 ⟨by linarith, h1⟩
  · filter_upwards [hs1 k hk, hs2 k hk, Lp.coeFn_neg (h01Val (u k))] with y h1 h2 hn
    have hnv : h01Val (-u k) y = -h01Val (u k) y := by change (WithLp.ofLp (-(u k).1)).1 y = _; rw [WithLp.ofLp_neg, Prod.fst_neg, hn]; rfl
    rw [hnv] at h2; exact abs_le.2 ⟨by linarith, h1⟩

private theorem rothe_discrete_pde_err {d : ℕ} {Ω : Set (Vec d)} (hΩ : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω) (a : CoefficientField d) (b : ℝ → Vec d → Vec d)
    (F : TimeVelocity d → ℝ) (ha : IsSmoothCoefficient a)
    (hb : ContDiff ℝ (⊤ : ℕ∞) (fun z : TimeVelocity d => b z.1 z.2)) (hF : ContDiff ℝ (⊤ : ℕ∞) F)
    {a₀ r₁ lam Ca Cd MF : ℝ} (ha₀r₁ : a₀ < r₁) (hlam : 0 < lam) (hMF : 0 ≤ MF)
    (hlo : HasLowerEllipticity lam a)
    (φ : Vec (d + 1) → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hφc : HasCompactSupport φ)
    (hφs : tsupport φ ⊆ (tvEquivVec d).symm ⁻¹' (Ioo a₀ r₁ ×ˢ Ω)) :
    let D := Ioo a₀ r₁ ×ˢ Ω
    let adjΦ : TimeVelocity d → ℝ := fun z =>
      KineticAleksandrov.hormanderAdjointTest (parabolicHormanderFields (fun z => a z.1 z.2) (fun z => b z.1 z.2))
        (fun _ => 0) φ (tvEquivVec d z)
    ∃ C_err : ℝ, 0 ≤ C_err ∧ ∀ (N : ℕ), 0 < N →
      let h := (r₁ - a₀) / (N : ℝ)
      ∀ u : ℕ → H01 Ω, u 0 = 0 →
        (∀ k, 1 ≤ k → k ≤ N → ∀ v : H01 Ω,
          inner ℝ (h01Val (u k) - h01Val (u (k - 1))) (h01Val v) + h * rotheBilin a b (r₁ - (k : ℝ) * h) (u k) v =
            h * ∫ y, (-F (r₁ - (k : ℝ) * h, y)) * h01Val v y ∂(volumeOn Ω)) →
        (∀ k ≤ N, ∀ᵐ y ∂(volumeOn Ω), |h01Val (u k) y| ≤ (r₁ - a₀) * MF) →
        |(∑ k ∈ Finset.Icc 1 N, ∫ s in Ioc (r₁ - (k : ℝ) * h) (r₁ - ((k - 1 : ℕ) : ℝ) * h),
            ∫ y in Ω, h01Val (u k) y * adjΦ (s, y)) - ∫ z in D, F z * φ (tvEquivVec d z)| ≤ C_err * h := by
  intro D adjΦ
  have : IsFiniteMeasure (volumeOn Ω) := isFiniteMeasure_volumeOn hΩb
  let Φ : TimeVelocity d → ℝ := fun z => φ (tvEquivVec d z)
  have hΦ_cd : ContDiff ℝ (⊤ : ℕ∞) Φ := hφ.comp (tvEquivVec d).contDiff
  have hΦ_supp : HasCompactSupport Φ := hφc.comp_homeomorph (tvEquivVec d).toHomeomorph
  have hΦ_tsupp : tsupport Φ ⊆ D := fun z hz => by
    change z ∈ tsupport (φ ∘ ⇑(tvEquivVec d).toHomeomorph) at hz
    rw [tsupport_comp_eq_preimage φ (tvEquivVec d).toHomeomorph] at hz
    have h2 := hφs hz
    exact ⟨by simpa using h2.1, by simpa using h2.2⟩
  obtain ⟨hdtΦ_cd, hdtΦ_supp, hS_cd, hS_supp, hadj_eq, hS_slice, hadj_cont, hadj_supp⟩ :=
    adjΦ_props hΩ a b ha hb hlam hlo φ hφ hφc hφs
  let dtΦ : TimeVelocity d → ℝ := fun z => fderiv ℝ φ (tvEquivVec d z) (basisVec 0)
  let S : TimeVelocity d → ℝ := adjS a b φ
  obtain ⟨L_dt, hL_dt0, hL_dt⟩ := exists_time_lipschitz_of_cc1 (hdtΦ_cd.of_le (by simp)) hdtΦ_supp
  obtain ⟨L_S, hL_S0, hL_S⟩ := exists_time_lipschitz_of_cc1 (hS_cd.of_le (by simp)) hS_supp
  obtain ⟨L_F, hL_F0, hL_F⟩ := exists_time_lipschitz_of_cc1 ((hF.mul hΦ_cd).of_le (by simp)) hΦ_supp.mul_left
  let volΩ : ℝ := (volume Ω).toReal
  let C_err : ℝ := ((r₁ - a₀) * MF * (L_dt + L_S) + L_F) * (r₁ - a₀) * volΩ
  refine ⟨C_err, by have := sub_pos.2 ha₀r₁; have := ENNReal.toReal_nonneg (a := volume Ω); dsimp [C_err, volΩ]; positivity,
    fun N hN => ?_⟩
  intro h u hu0 hu_eq hu_bd
  have hh_pos : 0 < h := div_pos (sub_pos.2 ha₀r₁) (Nat.cast_pos.2 hN)
  have hNh : (N : ℝ) * h = r₁ - a₀ := mul_div_cancel₀ _ (Nat.cast_pos.2 hN).ne'
  let t : ℕ → ℝ := fun k => r₁ - (k : ℝ) * h
  have ht_step : ∀ k : ℕ, t k - t (k + 1) = h := fun k => by dsimp [t]; push_cast; ring
  have hslice_cc1 : ∀ s : ℝ, IsCc1 Ω (fun y => Φ (s, y)) := fun s =>
    ⟨(hΦ_cd.comp (contDiff_const.prodMk contDiff_id)).of_le (by simp),
     HasCompactSupport.of_support_subset_isCompact (hΦ_supp.isCompact.image continuous_snd) fun y hy => ⟨(s, y), subset_tsupport Φ hy, rfl⟩,
     fun y hy => (hΦ_tsupp ((closure_minimal (t := {w : Vec d | (s, w) ∈ tsupport Φ})
       (fun w hw => subset_tsupport Φ hw) ((isClosed_tsupport Φ).preimage (continuous_const.prodMk continuous_id))) hy)).2⟩
  let v : ℕ → H01 Ω := fun k => ⟨cc1Embed (fun y => Φ (t k, y)) (hslice_cc1 (t k)), subset_closure ⟨_, hslice_cc1 (t k), rfl⟩⟩
  have hS_mem_slice : ∀ s : ℝ, MemLp (fun y => S (s, y)) 2 (volumeOn Ω) := fun s =>
    (hS_cd.continuous.comp (continuous_const.prodMk continuous_id)).memLp_of_hasCompactSupport (p := 2)
      (HasCompactSupport.of_support_subset_isCompact (hS_supp.isCompact.image continuous_snd) fun y hy => ⟨(s, y), subset_tsupport S hy, rfl⟩)
  have hΦ_mem_slice : ∀ s : ℝ, MemLp (fun y => Φ (s, y)) 2 (volumeOn Ω) := fun s =>
    (hslice_cc1 s).1.continuous.memLp_of_hasCompactSupport (p := 2) (hslice_cc1 s).2.1
  -- Step 1: Discrete summed Rothe equation with summation by parts and spatial IBP
  have hdisc_sum : (∑ k ∈ Finset.Icc 1 N,
      ∫ y in Ω, h01Val (u k) y * ((Φ (t k, y) - Φ (t (k + 1), y)) - h * S (t k, y))) =
      ∑ k ∈ Finset.Icc 1 N, h * ∫ y in Ω, (-F (t k, y)) * Φ (t k, y) := by
    have hrothe_k : ∀ k ∈ Finset.Icc 1 N,
        (∫ y in Ω, (h01Val (u k) y - h01Val (u (k - 1)) y) * Φ (t k, y)) - h * ∫ y in Ω, h01Val (u k) y * S (t k, y) =
        h * ∫ y in Ω, (-F (t k, y)) * Φ (t k, y) := fun k hk => by
      have h0 := hu_eq k (Finset.mem_Icc.1 hk).1 (Finset.mem_Icc.1 hk).2 (v k)
      have hinner : inner ℝ (h01Val (u k) - h01Val (u (k - 1))) (h01Val (v k)) =
          ∫ y in Ω, (h01Val (u k) y - h01Val (u (k - 1)) y) * Φ (t k, y) := by
        rw [L2.inner_def]; refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_sub (h01Val (u k)) (h01Val (u (k - 1))), cc1Embed_fst _ (hslice_cc1 (t k))] with y hsub hv'
        have hvv : h01Val (v k) y = Φ (t k, y) := hv'
        simp only [hsub, hvv, Pi.sub_apply, RCLike.inner_apply, conj_trivial]; ring
      have hbil : rotheBilin a b (t k) (u k) (v k) = -∫ y in Ω, h01Val (u k) y * S (t k, y) := by
        rw [rotheBilin_ibp_test a b ha hb (u k) (fun y => Φ (t k, y)) (hΦ_cd.comp (contDiff_const.prodMk contDiff_id))
          (hslice_cc1 (t k)).2.1 (hslice_cc1 (t k)).2.2]
        congr 1; exact integral_congr_ae (Eventually.of_forall fun y => by dsimp only [S]; rw [hS_slice])
      have hrhs : ∫ y, (-F (t k, y)) * h01Val (v k) y ∂(volumeOn Ω) = ∫ y in Ω, (-F (t k, y)) * Φ (t k, y) :=
        integral_congr_ae ((cc1Embed_fst _ (hslice_cc1 (t k))).mono fun y hy => by
          have hvv : h01Val (v k) y = Φ (t k, y) := hy; dsimp only; rw [hvv])
      rw [hinner, hbil, hrhs] at h0; linarith
    have hsum := Finset.sum_congr rfl hrothe_k
    rw [Finset.sum_sub_distrib] at hsum
    have hint_uv : ∀ k m, Integrable (fun y => h01Val (u k) y * Φ (t m, y)) (volumeOn Ω) := fun k m =>
      (Lp.memLp (h01Val (u k))).integrable_mul (hΦ_mem_slice (t m))
    have hsbp : (∑ k ∈ Finset.Icc 1 N, ∫ y in Ω, (h01Val (u k) y - h01Val (u (k - 1)) y) * Φ (t k, y)) =
        ∑ k ∈ Finset.Icc 1 N, ∫ y in Ω, h01Val (u k) y * (Φ (t k, y) - Φ (t (k + 1), y)) := by
      have hsp1 : ∀ k ∈ Finset.Icc 1 N, ∫ y in Ω, (h01Val (u k) y - h01Val (u (k - 1)) y) * Φ (t k, y) =
          (∫ y in Ω, h01Val (u k) y * Φ (t k, y)) - ∫ y in Ω, h01Val (u (k - 1)) y * Φ (t k, y) := fun k _ => by
        rw [← integral_sub (hint_uv k k) (hint_uv (k - 1) k)]; exact integral_congr_ae (Eventually.of_forall fun _ => by ring)
      have hsp2 : ∀ k ∈ Finset.Icc 1 N, ∫ y in Ω, h01Val (u k) y * (Φ (t k, y) - Φ (t (k + 1), y)) =
          (∫ y in Ω, h01Val (u k) y * Φ (t k, y)) - ∫ y in Ω, h01Val (u k) y * Φ (t (k + 1), y) := fun k _ => by
        rw [← integral_sub (hint_uv k k) (hint_uv k (k + 1))]; exact integral_congr_ae (Eventually.of_forall fun _ => by ring)
      rw [Finset.sum_congr rfl hsp1, Finset.sum_sub_distrib, Finset.sum_congr rfl hsp2, Finset.sum_sub_distrib]
      congr 1
      let g : ℕ → ℝ := fun k => ∫ y in Ω, h01Val (u k) y * Φ (t (k + 1), y)
      have hg0 : g 0 = 0 := integral_eq_zero_of_ae (by
        filter_upwards [Lp.coeFn_zero ℝ 2 (volumeOn Ω)] with y hy; rw [hu0]; change (0 : RScal Ω) y * _ = 0; rw [hy]; simp)
      have hgN : g N = 0 := integral_eq_zero_of_ae (Eventually.of_forall fun y => by
        have h0 : Φ (t (N + 1), y) = 0 := image_eq_zero_of_notMem_tsupport fun hm => by
          have := (hΦ_tsupp hm).1.1; dsimp [t] at this; push_cast at this; linarith
        dsimp only; rw [h0, mul_zero]; rfl)
      have hshift : (∑ k ∈ Finset.Icc 1 N, ∫ y in Ω, h01Val (u (k - 1)) y * Φ (t k, y)) = ∑ k ∈ Finset.Icc 0 (N - 1), g k :=
        Finset.sum_bij (fun k _ => k - 1) (fun k hk => by rw [Finset.mem_Icc] at hk ⊢; omega)
          (fun _ hk₁ _ hk₂ h => by rw [Finset.mem_Icc] at hk₁ hk₂; omega)
          (fun j hj => by rw [Finset.mem_Icc] at hj; exact ⟨j + 1, Finset.mem_Icc.2 ⟨by omega, by omega⟩, by omega⟩)
          (fun k hk => by rw [Finset.mem_Icc] at hk; simp [g, show k - 1 + 1 = k by omega])
      rw [hshift]; change ∑ k ∈ Finset.Icc 0 (N - 1), g k = ∑ k ∈ Finset.Icc 1 N, g k
      have h1 : Finset.Icc 0 (N - 1) = insert 0 (Finset.Icc 1 (N - 1)) := by ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have h2 : Finset.Icc 1 N = insert N (Finset.Icc 1 (N - 1)) := by ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [h1, Finset.sum_insert (by simp), hg0, zero_add, h2, Finset.sum_insert (by simp; omega), hgN, zero_add]
    rw [hsbp] at hsum; rw [← hsum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hint_S : Integrable (fun y => h01Val (u k) y * S (t k, y)) (volumeOn Ω) :=
      (Lp.memLp (h01Val (u k))).integrable_mul (hS_mem_slice (t k))
    have hint_d : Integrable (fun y => h01Val (u k) y * (Φ (t k, y) - Φ (t (k + 1), y))) (volumeOn Ω) :=
      ((hint_uv k k).sub (hint_uv k (k + 1))).congr (Eventually.of_forall fun _ => by dsimp only [Pi.sub_apply]; ring)
    rw [← integral_const_mul, ← integral_sub hint_d (hint_S.const_mul h)]
    exact integral_congr_ae (Eventually.of_forall fun _ => by ring)
  -- Step 2: Compare LHS continuous integral with discrete sum
  have hLHS_err : |(∑ k ∈ Finset.Icc 1 N, ∫ s in Ioc (t k) (t (k - 1)), ∫ y in Ω, h01Val (u k) y * adjΦ (s, y)) +
      (∑ k ∈ Finset.Icc 1 N, ∫ y in Ω, h01Val (u k) y * ((Φ (t k, y) - Φ (t (k + 1), y)) - h * S (t k, y)))| ≤
      (r₁ - a₀) * MF * (L_dt + L_S) * (r₁ - a₀) * volΩ * h := by
    rw [← Finset.sum_add_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    obtain ⟨Madj, hMadj⟩ := hadj_supp.exists_bound_of_continuous hadj_cont
    have hterm_k : ∀ k ∈ Finset.Icc 1 N,
        |(∫ s in Ioc (t k) (t (k - 1)), ∫ y in Ω, h01Val (u k) y * adjΦ (s, y)) +
          (∫ y in Ω, h01Val (u k) y * ((Φ (t k, y) - Φ (t (k + 1), y)) - h * S (t k, y)))| ≤
        (r₁ - a₀) * MF * (L_dt + L_S) * volΩ * h ^ 2 := fun k hk => by
      have hk1 := (Finset.mem_Icc.1 hk).1; have hkN := (Finset.mem_Icc.1 hk).2
      have htk_len : t (k - 1) - t k = h := by obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0); exact ht_step m
      have htk_le : t k ≤ t (k - 1) := by linarith
      haveI : IsFiniteMeasure (volume.restrict (Ioc (t k) (t (k - 1)))) :=
        ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
      have hprod_int : Integrable (fun z : TimeVelocity d => h01Val (u k) z.2 * adjΦ z)
          ((volume.restrict (Ioc (t k) (t (k - 1)))).prod (volumeOn Ω)) := by
        refine Integrable.of_bound (((Lp.aestronglyMeasurable (h01Val (u k))).comp_snd).mul hadj_cont.aestronglyMeasurable)
          ((r₁ - a₀) * MF * max Madj 0) ?_
        filter_upwards [Measure.QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd (hu_bd k hkN)] with z hz
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul hz ((by simpa [Real.norm_eq_abs] using hMadj z : |adjΦ z| ≤ Madj).trans (le_max_left _ _))
          (abs_nonneg _) (by have := sub_pos.2 ha₀r₁; positivity)
      have hswap : (∫ s in Ioc (t k) (t (k - 1)), ∫ y in Ω, h01Val (u k) y * adjΦ (s, y)) =
          ∫ y in Ω, h01Val (u k) y * ∫ s in Ioc (t k) (t (k - 1)), adjΦ (s, y) := by
        rw [← integral_prod _ hprod_int, integral_prod_symm _ hprod_int]
        exact integral_congr_ae (Eventually.of_forall fun _ => by dsimp only; rw [integral_const_mul])
      rw [hswap]
      have h1_int : Integrable (fun y => h01Val (u k) y * ∫ s in Ioc (t k) (t (k - 1)), adjΦ (s, y)) (volumeOn Ω) :=
        hprod_int.integral_prod_right.congr (Eventually.of_forall fun _ => by dsimp only; rw [integral_const_mul])
      have h2_int : Integrable (fun y => h01Val (u k) y * ((Φ (t k, y) - Φ (t (k + 1), y)) - h * S (t k, y))) (volumeOn Ω) :=
        (Lp.memLp (h01Val (u k))).integrable_mul (((hΦ_mem_slice (t k)).sub (hΦ_mem_slice (t (k + 1)))).sub ((hS_mem_slice (t k)).const_mul h))
      rw [← integral_add h1_int h2_int]
      have hpt_err : ∀ y : Vec d,
          |(∫ s in Ioc (t k) (t (k - 1)), adjΦ (s, y)) + ((Φ (t k, y) - Φ (t (k + 1), y)) - h * S (t k, y))| ≤ (L_dt + L_S) * h ^ 2 := fun y => by
        have hftc : Φ (t k, y) - Φ (t (k + 1), y) = ∫ s in (t k)..(t (k - 1)), dtΦ (s - h, y) := by
          have hd : ∀ s ∈ Set.uIcc (t (k + 1)) (t k), HasDerivAt (fun r => Φ (r, y)) (dtΦ (s, y)) s := fun s _ => by
            dsimp only [dtΦ]; rw [← deriv_tvEquivVec_time (hφ.differentiable (by simp) _)]
            exact ((hΦ_cd.comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp) s).hasDerivAt
          have hi : IntervalIntegrable (fun s => dtΦ (s, y)) volume (t (k + 1)) (t k) :=
            (hdtΦ_cd.continuous.comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _
          have h0 := (intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi).symm
          have hc := intervalIntegral.integral_comp_sub_right (fun s => dtΦ (s, y)) h (a := t k) (b := t (k - 1))
          rw [show t k - h = t (k + 1) by linarith [ht_step k], show t (k - 1) - h = t k by linarith] at hc
          exact h0.trans hc.symm
        have hcomb : (∫ s in Ioc (t k) (t (k - 1)), adjΦ (s, y)) + ((Φ (t k, y) - Φ (t (k + 1), y)) - h * S (t k, y)) =
            ∫ s in (t k)..(t (k - 1)), ((dtΦ (s - h, y) - dtΦ (s, y)) + (S (s, y) - S (t k, y))) := by
          have hi1 : IntervalIntegrable (fun s => -dtΦ (s, y) + S (s, y)) volume (t k) (t (k - 1)) :=
            ((hdtΦ_cd.continuous.comp (continuous_id.prodMk continuous_const)).neg.add
              (hS_cd.continuous.comp (continuous_id.prodMk continuous_const))).intervalIntegrable _ _
          have hi2 : IntervalIntegrable (fun s => dtΦ (s - h, y)) volume (t k) (t (k - 1)) :=
            (hdtΦ_cd.continuous.comp ((continuous_id.sub continuous_const).prodMk continuous_const)).intervalIntegrable _ _
          rw [← intervalIntegral.integral_of_le htk_le, intervalIntegral.integral_congr fun s _ => hadj_eq (s, y),
            hftc, show h * S (t k, y) = ∫ _ in (t k)..(t (k - 1)), S (t k, y) by rw [intervalIntegral.integral_const, smul_eq_mul, htk_len],
            ← intervalIntegral.integral_sub hi2 intervalIntegrable_const,
            ← intervalIntegral.integral_add hi1 (hi2.sub intervalIntegrable_const)]
          exact intervalIntegral.integral_congr fun _ _ => by ring
        rw [hcomb]
        have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const
          (f := fun s => (dtΦ (s - h, y) - dtΦ (s, y)) + (S (s, y) - S (t k, y)))
          (a := t k) (b := t (k - 1)) (C := (L_dt + L_S) * h) fun s hs => by
          rw [Set.uIoc_of_le htk_le] at hs; rw [Real.norm_eq_abs]
          have h1 : |dtΦ (s - h, y) - dtΦ (s, y)| ≤ L_dt * h := by
            have := hL_dt (s - h) s y; rwa [show s - h - s = -h by ring, abs_neg, abs_of_pos hh_pos] at this
          have h2 : |S (s, y) - S (t k, y)| ≤ L_S * h :=
            (hL_S s (t k) y).trans (mul_le_mul_of_nonneg_left (by rw [abs_of_nonneg (sub_nonneg.2 hs.1.le)]; linarith [hs.2]) hL_S0)
          linarith [abs_add_le (dtΦ (s - h, y) - dtΦ (s, y)) (S (s, y) - S (t k, y))]
        rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 htk_le), htk_len] at hnorm; nlinarith
      calc |∫ y in Ω, _| ≤ ∫ y in Ω, |_| := abs_integral_le_integral_abs
        _ ≤ ∫ _ in Ω, ((r₁ - a₀) * MF * ((L_dt + L_S) * h ^ 2)) := by
            refine integral_mono_ae (h1_int.add h2_int).abs (integrable_const _) ?_
            filter_upwards [hu_bd k hkN] with y hy
            rw [← mul_add, abs_mul]; exact mul_le_mul hy (hpt_err y) (abs_nonneg _) (by have := sub_pos.2 ha₀r₁; positivity)
        _ = (r₁ - a₀) * MF * (L_dt + L_S) * volΩ * h ^ 2 := by rw [setIntegral_const, smul_eq_mul, Measure.real]; dsimp [volΩ]; ring
    calc _ ≤ ∑ _ ∈ Finset.Icc 1 N, ((r₁ - a₀) * MF * (L_dt + L_S) * volΩ * h ^ 2) := Finset.sum_le_sum hterm_k
      _ = (N : ℝ) * ((r₁ - a₀) * MF * (L_dt + L_S) * volΩ * h ^ 2) := by rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
      _ = _ := by rw [show (N : ℝ) * ((r₁ - a₀) * MF * (L_dt + L_S) * volΩ * h ^ 2) = (r₁ - a₀) * MF * (L_dt + L_S) * ((N : ℝ) * h) * volΩ * h by ring, hNh]
  -- Step 3: Compare RHS discrete sum with `-∫_D F * Φ`
  have hRHS_err : |(∑ k ∈ Finset.Icc 1 N, h * ∫ y in Ω, (-F (t k, y)) * Φ (t k, y)) + ∫ z in D, F z * Φ z| ≤
      L_F * (r₁ - a₀) * volΩ * h := by
    obtain ⟨hpart, hdisj, _⟩ := partition_Ioc_props ha₀r₁ hN
    have hprod_F : Integrable (fun z : TimeVelocity d => F z * Φ z) ((volume.restrict (Ioo a₀ r₁)).prod (volumeOn Ω)) := by
      rw [Measure.prod_restrict]; exact ((hF.continuous.mul hΦ_cd.continuous).integrable_of_hasCompactSupport hΦ_supp.mul_left).integrableOn
    have hD_int : ∫ z in D, F z * Φ z = ∑ k ∈ Finset.Icc 1 N, ∫ s in Ioc (t k) (t (k - 1)), ∫ y in Ω, F (s, y) * Φ (s, y) := by
      change ∫ z, F z * Φ z ∂((volume : Measure ℝ).prod (volume : Measure (Vec d)) |>.restrict (Ioo a₀ r₁ ×ˢ Ω)) = _
      rw [← Measure.prod_restrict, integral_prod _ hprod_F, setIntegral_congr_set Ioo_ae_eq_Ioc,
        hpart, integral_biUnion_finset (Finset.Icc 1 N) (fun _ _ => measurableSet_Ioc) hdisj]
      exact fun k hk => (IntegrableOn.congr_set_ae hprod_F.integral_prod_left Ioo_ae_eq_Ioc.symm).mono_set
        (by rw [hpart]; exact Set.subset_biUnion_of_mem (u := fun k => Ioc (t k) (t (k - 1))) hk)
    rw [hD_int, ← Finset.sum_add_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hterm_k : ∀ k ∈ Finset.Icc 1 N,
        |h * (∫ y in Ω, (-F (t k, y)) * Φ (t k, y)) + ∫ s in Ioc (t k) (t (k - 1)), ∫ y in Ω, F (s, y) * Φ (s, y)| ≤
        L_F * volΩ * h ^ 2 := fun k hk => by
      have hk1 := (Finset.mem_Icc.1 hk).1
      have htk_len : t (k - 1) - t k = h := by obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0); exact ht_step m
      have htk_le : t k ≤ t (k - 1) := by linarith
      have hint1 : IntegrableOn (fun _ => ∫ y in Ω, (-F (t k, y)) * Φ (t k, y)) (Ioc (t k) (t (k - 1))) volume :=
        integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
      have hint2 : IntegrableOn (fun s => ∫ y in Ω, F (s, y) * Φ (s, y)) (Ioc (t k) (t (k - 1))) volume :=
        (by rw [Measure.prod_restrict]; exact ((hF.continuous.mul hΦ_cd.continuous).integrable_of_hasCompactSupport hΦ_supp.mul_left).integrableOn :
          Integrable (fun z : TimeVelocity d => F z * Φ z) ((volume.restrict (Ioc (t k) (t (k - 1)))).prod (volumeOn Ω))).integral_prod_left
      rw [show h * (∫ y in Ω, (-F (t k, y)) * Φ (t k, y)) = ∫ _ in Ioc (t k) (t (k - 1)), ∫ y in Ω, (-F (t k, y)) * Φ (t k, y) by
        rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le htk_le, htk_len], ← integral_add hint1 hint2]
      calc |∫ s in Ioc (t k) (t (k - 1)), _| ≤ ∫ s in Ioc (t k) (t (k - 1)), |_| := abs_integral_le_integral_abs
        _ ≤ ∫ _ in Ioc (t k) (t (k - 1)), (L_F * volΩ * h) := by
            refine setIntegral_mono_on (hint1.add hint2).abs
              (integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)) measurableSet_Ioc fun s hs => ?_
            have hFi : ∀ r : ℝ, Integrable (fun y => F (r, y) * Φ (r, y)) (volumeOn Ω) := fun r =>
              (((hF.continuous.mul hΦ_cd.continuous).comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
                (HasCompactSupport.of_support_subset_isCompact (hΦ_supp.isCompact.image continuous_snd) fun y hy =>
                  ⟨(r, y), subset_tsupport Φ (fun h0 => hy (by simp [h0])), rfl⟩)).integrableOn
            have hneg : ∫ y in Ω, (-F (t k, y)) * Φ (t k, y) = -∫ y in Ω, F (t k, y) * Φ (t k, y) := by
              rw [← integral_neg]; exact integral_congr_ae (Eventually.of_forall fun _ => by ring)
            rw [hneg, neg_add_eq_sub, ← integral_sub (hFi s) (hFi (t k))]
            calc |∫ y in Ω, _| ≤ ∫ y in Ω, |_| := abs_integral_le_integral_abs
              _ ≤ ∫ _ in Ω, (L_F * h) := setIntegral_mono_on ((hFi s).sub (hFi (t k))).abs
                  (integrableOn_const hΩb.measure_lt_top.ne) hΩ.measurableSet fun y _ =>
                  (hL_F s (t k) y).trans (mul_le_mul_of_nonneg_left (by rw [abs_of_nonneg (sub_nonneg.2 hs.1.le)]; linarith [hs.2]) hL_F0)
              _ = L_F * volΩ * h := by rw [setIntegral_const, smul_eq_mul, Measure.real]; dsimp [volΩ]; ring
        _ = L_F * volΩ * h ^ 2 := by rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le htk_le, htk_len]; ring
    calc _ ≤ ∑ _ ∈ Finset.Icc 1 N, (L_F * volΩ * h ^ 2) := Finset.sum_le_sum hterm_k
      _ = (N : ℝ) * (L_F * volΩ * h ^ 2) := by rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
      _ = _ := by rw [show (N : ℝ) * (L_F * volΩ * h ^ 2) = L_F * ((N : ℝ) * h) * volΩ * h by ring, hNh]
  change |(∑ k ∈ Finset.Icc 1 N, ∫ s in Ioc (t k) (t (k - 1)), ∫ y in Ω, h01Val (u k) y * adjΦ (s, y)) - ∫ z in D, F z * Φ z| ≤ C_err * h
  rw [show (∑ k ∈ Finset.Icc 1 N, ∫ s in Ioc (t k) (t (k - 1)), ∫ y in Ω, h01Val (u k) y * adjΦ (s, y)) - ∫ z in D, F z * Φ z =
      ((∑ k ∈ Finset.Icc 1 N, ∫ s in Ioc (t k) (t (k - 1)), ∫ y in Ω, h01Val (u k) y * adjΦ (s, y)) +
        ∑ k ∈ Finset.Icc 1 N, ∫ y in Ω, h01Val (u k) y * ((Φ (t k, y) - Φ (t (k + 1), y)) - h * S (t k, y))) -
      ((∑ k ∈ Finset.Icc 1 N, h * ∫ y in Ω, (-F (t k, y)) * Φ (t k, y)) + ∫ z in D, F z * Φ z) by rw [hdisc_sum]; ring]
  calc _ ≤ _ + _ := abs_sub _ _
    _ ≤ (r₁ - a₀) * MF * (L_dt + L_S) * (r₁ - a₀) * volΩ * h + L_F * (r₁ - a₀) * volΩ * h := add_le_add hLHS_err hRHS_err
    _ = C_err * h := by dsimp [C_err]; ring

private lemma continuousOn_le_of_ae_le_open {d : ℕ} {D : Set (TimeVelocity d)} (hD : IsOpen D)
    {f g : TimeVelocity d → ℝ} (hf : ContinuousOn f D) (hg : ContinuousOn g D)
    (hae : ∀ᵐ z ∂(volume.restrict D), f z ≤ g z) : ∀ z ∈ D, f z ≤ g z := by
  intro z₀ hz₀; by_contra hgt; push Not at hgt
  have hopen : IsOpen {z ∈ D | g z < f z} := by
    rw [show {z ∈ D | g z < f z} = D ∩ (fun z => f z - g z) ⁻¹' Ioi 0 by ext z; simp [sub_pos]]
    exact ContinuousOn.isOpen_inter_preimage (hf.sub hg) hD isOpen_Ioi
  have hzero : volume {z ∈ D | g z < f z} = 0 := by
    rw [show volume {z ∈ D | g z < f z} = (volume.restrict D) {z ∈ D | g z < f z} by
      rw [Measure.restrict_apply hopen.measurableSet, Set.inter_eq_left.2 fun _ hz => hz.1]]
    exact measure_mono_null (fun _ hz => not_le.2 hz.2) hae
  exact (hopen.measure_pos volume ⟨z₀, hz₀, hgt⟩).ne' hzero

/-- Classical smooth interior solution on `(a₀, r₁) × Ω` with sharp time and spatial barrier
envelopes, constructed via Rothe's method and Hörmander hypoellipticity. -/
theorem exists_rothe_interior_solution {d : ℕ} (_hd : 0 < d) {Ω : Set (Vec d)}
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) (a₀ r₁ lam : ℝ)
    (ha₀r₁ : a₀ < r₁) (hlam : 0 < lam)
    (a : CoefficientField d) (b : ℝ → Vec d → Vec d)
    (ha : IsSmoothCoefficient a) (hb : ContDiff ℝ (⊤ : ℕ∞) (fun z : TimeVelocity d => b z.1 z.2))
    (hlo : HasLowerEllipticity lam a) (F : TimeVelocity d → ℝ) (hF : ContDiff ℝ (⊤ : ℕ∞) F)
    (q : Vec d → ℝ) (hq : ContDiff ℝ (⊤ : ℕ∞) q)
    (hq_pos : ∀ y ∈ Ω, 0 < q y) (hq_bdry : ∀ y ∈ frontier Ω, q y = 0)
    (MF : ℝ) (hMF : 0 ≤ MF)
    (hFB : ∀ z ∈ scalarParabolicClosedCylinder a₀ r₁ Ω, |F z| ≤ MF)
    (hq_op : ∀ t ∈ Icc a₀ r₁, ∀ y ∈ Ω,
      scalarParabolicZeroOrderOperator a b (fun _ _ => 0) (fun p => q p.2) (t, y) ≤ -MF) :
    ∃ w : TimeVelocity d → ℝ,
      IsScalarC12On w (scalarParabolicOpenCylinder a₀ r₁ Ω) ∧
      (∀ z ∈ scalarParabolicOpenCylinder a₀ r₁ Ω, scalarParabolicZeroOrderOperator a b (fun _ _ => 0) w z = F z) ∧
      (∀ z ∈ scalarParabolicOpenCylinder a₀ r₁ Ω, |w z| ≤ MF * (r₁ - z.1)) ∧
      (∀ z ∈ scalarParabolicOpenCylinder a₀ r₁ Ω, |w z| ≤ q z.2) := by
  have : IsFiniteMeasure (volumeOn Ω) := isFiniteMeasure_volumeOn hΩb
  have hK : IsCompact (scalarParabolicClosedCylinder a₀ r₁ Ω) := isCompact_Icc.prod hΩb.isCompact_closure
  obtain ⟨Ca0, hCa0⟩ := hK.exists_bound_of_continuousOn
    (continuous_finsetSum Finset.univ fun i _ => continuous_finsetSum Finset.univ fun j _ => (cd_a ha i j).continuous.abs).continuousOn
  let Ca := max Ca0 0
  have haB : ∀ t ∈ Icc a₀ r₁, ∀ y ∈ Ω, ∀ i j : Fin d, |a t y i j| ≤ Ca := fun t ht y hy i j => by
    have h1 : |a t y i j| ≤ ∑ i' : Fin d, ∑ j' : Fin d, |a t y i' j'| :=
      le_trans (Finset.single_le_sum (f := fun j' => |a t y i j'|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j))
        (Finset.single_le_sum (f := fun i' => ∑ j' : Fin d, |a t y i' j'|) (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i))
    have h2 := hCa0 (t, y) ⟨ht, subset_closure hy⟩
    rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)] at h2
    exact h1.trans (h2.trans (le_max_left _ _))
  obtain ⟨Cd0, hCd0⟩ := hK.exists_bound_of_continuousOn
    (continuous_finsetSum Finset.univ fun j _ => (continuous_divDrift a b ha hb j).abs).continuousOn
  let Cd := max Cd0 0
  have hdB : ∀ t ∈ Icc a₀ r₁, ∀ y ∈ Ω, ∀ j : Fin d, |divDrift a b t y j| ≤ Cd := fun t ht y hy j => by
    have h1 : |divDrift a b t y j| ≤ ∑ j' : Fin d, |divDrift a b t y j'| :=
      Finset.single_le_sum (f := fun j' => |divDrift a b t y j'|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
    have h2 := hCd0 (t, y) ⟨ht, subset_closure hy⟩
    rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)] at h2
    exact h1.trans (h2.trans (le_max_left _ _))
  obtain ⟨Q, hQ1, hQ2⟩ := mem_H01_of_barrier hΩ hΩb q (hq.of_le (by simp)) hq_pos hq_bdry
  let N₀ : ℕ := Nat.ceil ((r₁ - a₀) * ((d : ℝ) * Cd ^ 2) / lam) + 1
  choose u hu0 hu_eq hu_time hu_sp using fun n : ℕ =>
    exists_rothe_seq hΩ hΩb a b F ha hb hF ha₀r₁ hlam (le_max_right _ _) (le_max_right _ _) hMF hlo haB hdB
      (fun t ht y hy => hFB (t, y) ⟨ht, subset_closure hy⟩) q hq hq_pos Q hQ1 hQ2 hq_op (N := N₀ + n) (by dsimp [N₀]; omega) (by
        have hposN : 0 < N₀ + n := by dsimp [N₀]; omega
        have h1 : (r₁ - a₀) * ((d : ℝ) * Cd ^ 2) / lam ≤ ((N₀ + n : ℕ) : ℝ) :=
          (Nat.le_ceil _).trans (Nat.cast_le.2 (by dsimp [N₀]; omega))
        rw [div_mul_eq_mul_div, div_le_iff₀ (Nat.cast_pos.2 hposN)]; linarith [(div_le_iff₀ hlam).1 h1])
  let D : Set (TimeVelocity d) := Ioo a₀ r₁ ×ˢ Ω
  have hD : IsOpen D := isOpen_Ioo.prod hΩ
  let ν : Measure (TimeVelocity d) := volume.restrict D
  have hν_eq : ν = (volume.restrict (Ioo a₀ r₁)).prod (volumeOn Ω) := (Measure.prod_restrict (Ioo a₀ r₁) Ω).symm
  have : IsFiniteMeasure (volume.restrict (Ioo a₀ r₁)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
  have : IsFiniteMeasure ν := by rw [hν_eq]; infer_instance
  let hN_fn : ℕ → ℝ := fun n => (r₁ - a₀) / ((N₀ + n : ℕ) : ℝ)
  let tN_fn : ℕ → ℕ → ℝ := fun n k => r₁ - (k : ℝ) * hN_fn n
  let W_fun : ℕ → TimeVelocity d → ℝ := fun n z =>
    ∑ k ∈ Finset.Icc 1 (N₀ + n), if z.1 ∈ Ioc (tN_fn n k) (tN_fn n (k - 1)) then h01Val (u n k) z.2 else 0
  have hW_meas : ∀ n : ℕ, AEStronglyMeasurable (W_fun n) ν := fun n => by
    rw [hν_eq]; refine Finset.aestronglyMeasurable_fun_sum _ fun k _ => ?_
    exact ((((measurable_const (a := (1 : ℝ))).indicator (measurableSet_Ioc (a := tN_fn n k) (b := tN_fn n (k - 1)))).comp measurable_fst).aestronglyMeasurable.mul
      (Lp.aestronglyMeasurable (h01Val (u n k))).comp_snd).congr
      (Eventually.of_forall fun z => by simp only [Pi.mul_apply, Function.comp_apply, Set.indicator]; split_ifs <;> ring)
  have hW_ae_bounds : ∀ n : ℕ,
      (∀ᵐ z ∂ν, |W_fun n z| ≤ (r₁ - z.1) * MF + hN_fn n * MF) ∧
      (∀ᵐ z ∂ν, |W_fun n z| ≤ q z.2) ∧ (∀ᵐ z ∂ν, |W_fun n z| ≤ (r₁ - a₀) * MF) := fun n => by
    let N := N₀ + n
    have hNpos : 0 < N := by dsimp [N, N₀]; omega
    have hh_pos : 0 < hN_fn n := div_pos (sub_pos.2 ha₀r₁) (Nat.cast_pos.2 hNpos)
    have hNh : (N : ℝ) * hN_fn n = r₁ - a₀ := mul_div_cancel₀ _ (Nat.cast_pos.2 hNpos).ne'
    have huniq := (partition_Ioc_props ha₀r₁ (N := N) hNpos).2.2
    have hpt : ∀ z ∈ D, ∃ k ∈ Finset.Icc 1 N, z.1 ∈ Ioc (tN_fn n k) (tN_fn n (k - 1)) ∧ W_fun n z = h01Val (u n k) z.2 := fun z hz => by
      obtain ⟨k, hk, hsk, hu'⟩ := huniq z.1 hz.1
      exact ⟨k, hk, hsk, by dsimp only [W_fun]; rw [Finset.sum_eq_single k (fun j hj hne => if_neg fun h => hne (hu' j hj h)) (fun h => absurd hk h), if_pos hsk]⟩
    have hprod_t : ∀ᵐ z ∂ν, ∀ k ∈ Finset.Icc 1 N, |h01Val (u n k) z.2| ≤ (k : ℝ) * hN_fn n * MF := by
      rw [hν_eq]; exact Measure.QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd
        ((ae_ball_iff (Finset.countable_toSet _)).2 fun k hk => hu_time n k (Finset.mem_Icc.1 hk).2)
    have hprod_s : ∀ᵐ z ∂ν, ∀ k ∈ Finset.Icc 1 N, |h01Val (u n k) z.2| ≤ q z.2 := by
      rw [hν_eq]; exact Measure.QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd
        ((ae_ball_iff (Finset.countable_toSet _)).2 fun k hk => hu_sp n k (Finset.mem_Icc.1 hk).2)
    refine ⟨?_, ?_, ?_⟩
    · filter_upwards [ae_restrict_mem hD.measurableSet, hprod_t] with z hz ht
      obtain ⟨k, hk, hsk, hWeq⟩ := hpt z hz; rw [hWeq]
      have hk_le : (k : ℝ) * hN_fn n ≤ (r₁ - z.1) + hN_fn n := by
        obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by have := (Finset.mem_Icc.1 hk).1; omega : k ≠ 0)
        have := hsk.2; dsimp [tN_fn] at this ⊢; push_cast at this ⊢; linarith
      calc |h01Val (u n k) z.2| ≤ (k : ℝ) * hN_fn n * MF := ht k hk
        _ ≤ ((r₁ - z.1) + hN_fn n) * MF := mul_le_mul_of_nonneg_right hk_le hMF
        _ = _ := by ring
    · filter_upwards [ae_restrict_mem hD.measurableSet, hprod_s] with z hz hs
      obtain ⟨k, hk, _, hWeq⟩ := hpt z hz; rw [hWeq]; exact hs k hk
    · filter_upwards [ae_restrict_mem hD.measurableSet, hprod_t] with z hz ht
      obtain ⟨k, hk, _, hWeq⟩ := hpt z hz; rw [hWeq]
      exact (ht k hk).trans (mul_le_mul_of_nonneg_right (by
        calc (k : ℝ) * hN_fn n ≤ (N : ℝ) * hN_fn n := mul_le_mul_of_nonneg_right (Nat.cast_le.2 (Finset.mem_Icc.1 hk).2) hh_pos.le
          _ = r₁ - a₀ := hNh) hMF)
  have hW_mem : ∀ n, MemLp (W_fun n) 2 ν := fun n =>
    MemLp.of_bound (hW_meas n) ((r₁ - a₀) * MF) ((hW_ae_bounds n).2.2.mono fun _ hz => by simpa [Real.norm_eq_abs] using hz)
  let W_lp : ℕ → Lp ℝ 2 ν := fun n => (hW_mem n).toLp (W_fun n)
  obtain ⟨σ, W, hσ, hweak⟩ := exists_weak_subseq_hilbert W_lp (R := (r₁ - a₀) * MF * (ν Set.univ).toReal ^ (1 / 2 : ℝ)) fun n => by
    rw [Lp.norm_toLp]
    have h2 : eLpNorm (W_fun n) 2 ν ≤ ENNReal.ofReal ((r₁ - a₀) * MF) * ν Set.univ ^ (1 / 2 : ℝ) := by
      simpa [mul_comm, one_div] using eLpNorm_le_of_ae_bound (p := (2 : ℝ≥0∞)) (C := (r₁ - a₀) * MF) (hW_meas n)
        ((hW_ae_bounds n).2.2.mono fun _ hz => by rw [Real.norm_eq_abs]; exact hz)
    have hle := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.rpow_ne_top_of_nonneg (by norm_num) (measure_ne_top ν _))) h2
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by have := sub_pos.2 ha₀r₁; positivity), ← ENNReal.toReal_rpow] at hle
  have hh_tend : Tendsto (fun m => hN_fn (σ m)) atTop (𝓝 0) := by
    simpa [hN_fn] using tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.comp (((tendsto_add_atTop_nat N₀).comp hσ.tendsto_atTop).congr fun _ => Nat.add_comm _ _))
  have hW_ae_time : ∀ᵐ z ∂ν, |W z| ≤ MF * (r₁ - z.1) := by
    have htm : MemLp (fun z : TimeVelocity d => (r₁ - z.1) * MF) 2 ν :=
      MemLp.of_bound ((continuous_const.sub continuous_fst).mul continuous_const).aestronglyMeasurable ((r₁ - a₀) * MF) (by
        filter_upwards [ae_restrict_mem hD.measurableSet] with z hz
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sub_nonneg.2 hz.1.2.le) hMF)]
        exact mul_le_mul_of_nonneg_right (by linarith [hz.1.1]) hMF)
    filter_upwards [ae_abs_le_of_weak_limit_L2 htm hweak (by simpa using hh_tend.mul_const MF) fun m => by
      filter_upwards [MemLp.coeFn_toLp (hW_mem (σ m)), (hW_ae_bounds (σ m)).1] with z h1 h2; rwa [h1]] with z hz
    linarith
  have hW_ae_sp : ∀ᵐ z ∂ν, |W z| ≤ q z.2 := by
    obtain ⟨Cq, hCq⟩ := hΩb.isCompact_closure.exists_bound_of_continuousOn hq.continuous.continuousOn
    have hqm : MemLp (fun z : TimeVelocity d => q z.2) 2 ν := MemLp.of_bound (hq.continuous.comp continuous_snd).aestronglyMeasurable Cq
      (by filter_upwards [ae_restrict_mem hD.measurableSet] with z hz; exact hCq z.2 (subset_closure hz.2))
    exact ae_abs_le_of_weak_limit_L2 hqm hweak (ε := fun _ => (0 : ℝ)) tendsto_const_nhds fun m => by
      filter_upwards [MemLp.coeFn_toLp (hW_mem (σ m)), (hW_ae_bounds (σ m)).2.1] with z h1 h2; rw [h1, add_zero]; exact h2
  let U : Set (Vec (d + 1)) := (tvEquivVec d).symm ⁻¹' D
  have hU : IsOpen U := hD.preimage (tvEquivVec d).symm.continuous
  let X := parabolicHormanderFields (fun z => a z.1 z.2) (fun z => b z.1 z.2)
  have hmp_rest : MeasurePreserving (tvEquivVec d) ν (volume.restrict U) := by
    have h := (measurePreserving_tvEquivVec d).restrict_preimage_emb (tvEquivVec d).toHomeomorph.measurableEmbedding U
    rwa [show (tvEquivVec d) ⁻¹' U = D by ext z; simp [U]] at h
  have hWeak : KineticAleksandrov.HasWeakHormanderEquation U X (fun _ => 0)
      (fun x => F ((tvEquivVec d).symm x)) (fun x => W ((tvEquivVec d).symm x)) := by
    refine ⟨?_, hF.contDiffOn.comp (tvEquivVec d).symm.contDiff.contDiffOn fun _ _ => Set.mem_univ _, fun φ hφ hφc hφs => ?_⟩
    · refine IntegrableOn.locallyIntegrableOn ?_
      rw [IntegrableOn, ← hmp_rest.integrable_comp_emb (tvEquivVec d).toHomeomorph.measurableEmbedding]
      exact ((Lp.memLp W).integrable one_le_two).congr (Eventually.of_forall fun _ => by simp)
    let adjΦ : TimeVelocity d → ℝ := fun z => KineticAleksandrov.hormanderAdjointTest X (fun _ => 0) φ (tvEquivVec d z)
    obtain ⟨_, _, _, _, _, _, hadj_cont, hadj_supp⟩ := adjΦ_props hΩ a b ha hb hlam hlo φ hφ hφc hφs
    obtain ⟨C_err, hC_err0, herr⟩ := rothe_discrete_pde_err hΩ hΩb a b F ha hb hF (Ca := Ca) (Cd := Cd) ha₀r₁ hlam hMF hlo φ hφ hφc hφs
    have hadj_mem : MemLp adjΦ 2 ν := hadj_cont.memLp_of_hasCompactSupport (p := 2) hadj_supp
    let adjLp := hadj_mem.toLp adjΦ
    have hinner_eq : ∀ n : ℕ, inner ℝ (W_lp n) adjLp =
        ∑ k ∈ Finset.Icc 1 (N₀ + n), ∫ s in Ioc (tN_fn n k) (tN_fn n (k - 1)), ∫ y in Ω, h01Val (u n k) y * adjΦ (s, y) := fun n => by
      let N := N₀ + n
      have hNpos : 0 < N := by dsimp [N, N₀]; omega
      have hh_pos : 0 < hN_fn n := div_pos (sub_pos.2 ha₀r₁) (Nat.cast_pos.2 hNpos)
      have hNh : (N : ℝ) * hN_fn n = r₁ - a₀ := mul_div_cancel₀ _ (Nat.cast_pos.2 hNpos).ne'
      have hinner0 : inner ℝ (W_lp n) adjLp = ∫ z, W_fun n z * adjΦ z ∂ν := by
        rw [L2.inner_def]; refine integral_congr_ae ?_
        filter_upwards [MemLp.coeFn_toLp (hW_mem n), MemLp.coeFn_toLp hadj_mem] with z h1 h2
        rw [h1, h2, RCLike.inner_apply, conj_trivial]; ring
      rw [hinner0]
      have hsum_int : ∀ k ∈ Finset.Icc 1 N, Integrable (fun z : TimeVelocity d =>
          (if z.1 ∈ Ioc (tN_fn n k) (tN_fn n (k - 1)) then h01Val (u n k) z.2 else 0) * adjΦ z) ν := fun k hk => by
        refine (MemLp.of_bound (p := 2) (by rw [hν_eq]; exact ((((measurable_const (a := (1 : ℝ))).indicator (measurableSet_Ioc (a := tN_fn n k) (b := tN_fn n (k - 1)))).comp measurable_fst).aestronglyMeasurable.mul
          (Lp.aestronglyMeasurable (h01Val (u n k))).comp_snd).congr (Eventually.of_forall fun _ => by simp only [Pi.mul_apply, Function.comp_apply, Set.indicator]; split_ifs <;> ring))
          ((r₁ - a₀) * MF) ?_).integrable_mul hadj_mem
        rw [hν_eq]
        have hbd : ∀ᵐ z ∂((volume.restrict (Ioo a₀ r₁)).prod (volumeOn Ω)), |h01Val (u n k) z.2| ≤ (k : ℝ) * hN_fn n * MF :=
          Measure.QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd (hu_time n k (Finset.mem_Icc.1 hk).2)
        filter_upwards [hbd] with z hz
        split_ifs
        · rw [Real.norm_eq_abs]; exact hz.trans (mul_le_mul_of_nonneg_right
            (by calc (k : ℝ) * hN_fn n ≤ (N : ℝ) * hN_fn n := mul_le_mul_of_nonneg_right (Nat.cast_le.2 (Finset.mem_Icc.1 hk).2) hh_pos.le
                  _ = r₁ - a₀ := hNh) hMF)
        · rw [norm_zero]; have := sub_pos.2 ha₀r₁; positivity
      rw [show (fun z => W_fun n z * adjΦ z) = fun z => ∑ k ∈ Finset.Icc 1 N,
          (if z.1 ∈ Ioc (tN_fn n k) (tN_fn n (k - 1)) then h01Val (u n k) z.2 else 0) * adjΦ z from funext fun _ => Finset.sum_mul _ _ _,
        integral_finsetSum _ hsum_int]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hsub_Ioc : Ioc (tN_fn n k) (tN_fn n (k - 1)) ⊆ Ioc a₀ r₁ := fun s hs => by
        have : (k : ℝ) * hN_fn n ≤ (N : ℝ) * hN_fn n := mul_le_mul_of_nonneg_right (Nat.cast_le.2 (Finset.mem_Icc.1 hk).2) hh_pos.le
        have h1 := hs.1; have h2 := hs.2; dsimp [tN_fn] at h1 h2
        exact ⟨by linarith, by nlinarith [Nat.cast_nonneg (α := ℝ) (k - 1)]⟩
      rw [hν_eq, integral_prod _ (by rw [← hν_eq]; exact hsum_int k hk), setIntegral_congr_set Ioo_ae_eq_Ioc,
        show (fun s => ∫ y in Ω, (if s ∈ Ioc (tN_fn n k) (tN_fn n (k - 1)) then h01Val (u n k) y else 0) * adjΦ (s, y)) =
          (Ioc (tN_fn n k) (tN_fn n (k - 1))).indicator (fun s => ∫ y in Ω, h01Val (u n k) y * adjΦ (s, y)) from
          funext fun s => by simp only [Set.indicator]; split_ifs <;> simp,
        setIntegral_indicator measurableSet_Ioc, Set.inter_eq_self_of_subset_right hsub_Ioc]
    have hlim_D : ∫ z in D, W z * adjΦ z = ∫ z in D, F z * φ (tvEquivVec d z) := by
      rw [show ∫ z in D, W z * adjΦ z = inner ℝ W adjLp by
        rw [L2.inner_def]; refine integral_congr_ae ?_
        filter_upwards [MemLp.coeFn_toLp hadj_mem] with z hz; rw [hz, RCLike.inner_apply, conj_trivial]; ring]
      refine tendsto_nhds_unique (hweak adjLp) (Metric.tendsto_atTop.2 fun ε hε => ?_)
      obtain ⟨M0, hM0⟩ := Metric.tendsto_atTop.1 (by simpa using hh_tend.const_mul C_err : Tendsto (fun m => C_err * hN_fn (σ m)) atTop (𝓝 0)) ε hε
      refine ⟨M0, fun m hm => ?_⟩
      rw [Real.dist_eq, hinner_eq (σ m)]
      have hNpos : 0 < N₀ + σ m := by dsimp [N₀]; omega
      have hbd := herr (N₀ + σ m) hNpos (u (σ m)) (hu0 (σ m)) (hu_eq (σ m)) fun k hk => by
        filter_upwards [hu_time (σ m) k hk] with y hy
        have hNp : (0 : ℝ) < ((N₀ + σ m : ℕ) : ℝ) := Nat.cast_pos.2 hNpos
        exact hy.trans (mul_le_mul_of_nonneg_right (by
          calc (k : ℝ) * hN_fn (σ m) ≤ ((N₀ + σ m : ℕ) : ℝ) * hN_fn (σ m) :=
                mul_le_mul_of_nonneg_right (Nat.cast_le.2 hk) (div_pos (sub_pos.2 ha₀r₁) hNp).le
            _ = r₁ - a₀ := mul_div_cancel₀ _ hNp.ne') hMF)
      have hlt := hM0 m hm
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg hC_err0 (div_nonneg (sub_pos.2 ha₀r₁).le (Nat.cast_nonneg _)))] at hlt
      exact hbd.trans_lt hlt
    have hchg : ∀ g : Vec (d + 1) → ℝ, (∫ x in U, g x) = ∫ z in D, g (tvEquivVec d z) := fun g => by
      have h := (measurePreserving_tvEquivVec d).setIntegral_preimage_emb (tvEquivVec d).toHomeomorph.measurableEmbedding g U
      rw [show (tvEquivVec d) ⁻¹' U = D by ext z; simp [U]] at h; exact h.symm
    rw [hchg, hchg]; simpa [adjΦ] using hlim_D
  obtain ⟨f, hf_cd, hWf_ae⟩ := KineticAleksandrov.exists_smooth_aeRepresentative_of_hormander_aux hU X (fun _ => 0)
    (fun x => F ((tvEquivVec d).symm x)) (fun x => W ((tvEquivVec d).symm x))
    (parabolicHormanderFields_contDiffOn hD hlam (fun i j => (cd_a ha i j).contDiffOn) (fun j => (cd_b hb j).contDiffOn) fun z _ => hlo z.1 z.2)
    (parabolicHormanderFields_spans hlam fun z _ => hlo z.1 z.2) contDiffOn_const hWeak
  let w : TimeVelocity d → ℝ := fun z => f (tvEquivVec d z)
  have hw_c12 : IsScalarC12On w D := isScalarC12On_of_contDiffOn_vec hD hf_cd
  have hwW_ae : ∀ᵐ z ∂ν, w z = W z := (hmp_rest.quasiMeasurePreserving.ae hWf_ae).mono fun _ hz => by simpa [w] using hz.symm
  have hOp_cont : ContinuousOn (fun z => scalarParabolicZeroOrderOperator a b (fun _ _ => 0) w z) D := by
    refine ContinuousOn.congr ((hw_c12.2.2.2.1.add (continuousOn_finsetSum Finset.univ fun i _ => continuousOn_finsetSum Finset.univ fun j _ =>
      (cd_a ha i j).continuous.continuousOn.mul (continuousOn_pi.1 (continuousOn_pi.1 hw_c12.2.2.2.2.2 i) j))).add
      (continuousOn_finsetSum Finset.univ fun j _ => (cd_b hb j).continuous.continuousOn.mul ((continuous_apply j).comp_continuousOn hw_c12.2.2.2.2.1)))
      fun _ _ => by simp only [Pi.add_apply, Pi.mul_apply, Function.comp_apply, scalarParabolicZeroOrderOperator_apply, matrixContraction, vecDot, zero_mul, add_zero]
  refine ⟨w, hw_c12, fun z hz => ?_,
    continuousOn_le_of_ae_le_open hD hw_c12.continuousOn.abs (continuous_const.mul (continuous_const.sub continuous_fst)).continuousOn
      (by filter_upwards [hwW_ae, hW_ae_time] with z h1 h2; rwa [h1]),
    continuousOn_le_of_ae_le_open hD hw_c12.continuousOn.abs (hq.continuous.comp continuous_snd).continuousOn
      (by filter_upwards [hwW_ae, hW_ae_sp] with z h1 h2; rwa [h1])⟩
  have h0 := eq_zero_of_integral_mul_test_eq_zero hU
    ((hOp_cont.comp (tvEquivVec d).symm.continuous.continuousOn fun _ hx => hx).sub (hF.continuous.comp (tvEquivVec d).symm.continuous).continuousOn)
    (fun φ hφ hφc hφs => by
      have hibp := integral_parabolic_ibp_c12 hD hlam (fun i j => (cd_a ha i j).contDiffOn) (fun j => (cd_b hb j).contDiffOn)
        (c := fun _ => 0) contDiffOn_const (fun p _ => hlo p.1 p.2) hw_c12 hφ hφc hφs
      have heq_f : (∫ x in U, w ((tvEquivVec d).symm x) * KineticAleksandrov.hormanderAdjointTest X (fun _ => 0) φ x) =
          ∫ x in U, W ((tvEquivVec d).symm x) * KineticAleksandrov.hormanderAdjointTest X (fun _ => 0) φ x :=
        integral_congr_ae (hWf_ae.mono fun x hx => by change f ((tvEquivVec d) ((tvEquivVec d).symm x)) * _ = _; rw [ContinuousLinearEquiv.apply_symm_apply, ← hx])
      rw [heq_f, hWeak.2.2 φ hφ hφc hφs] at hibp
      simp only [Pi.sub_apply, Function.comp_apply]
      rw [show (∫ x in U, (scalarParabolicZeroOrderOperator a b (fun _ _ => 0) w ((tvEquivVec d).symm x) - F ((tvEquivVec d).symm x)) * φ x) =
          (∫ x in U, scalarParabolicZeroOrderOperator a b (fun _ _ => 0) w ((tvEquivVec d).symm x) * φ x) - ∫ x in U, F ((tvEquivVec d).symm x) * φ x by
        rw [← integral_sub (by exact integrableOn_mul_test hU (hOp_cont.comp (tvEquivVec d).symm.continuous.continuousOn fun _ hx => hx) hφ.continuous hφc hφs)
          (by exact integrableOn_mul_test hU (hF.continuous.comp (tvEquivVec d).symm.continuous).continuousOn hφ.continuous hφc hφs)]
        exact setIntegral_congr_fun hU.measurableSet fun _ _ => by ring]
      have hibp' : (∫ x in U, scalarParabolicZeroOrderOperator a b (fun _ _ => 0) w ((tvEquivVec d).symm x) * φ x) =
          ∫ x in U, F ((tvEquivVec d).symm x) * φ x := by
        rw [← hibp.symm]; exact setIntegral_congr_fun hU.measurableSet fun _ _ => by
          simp only [scalarParabolicZeroOrderOperator_apply, zero_mul, add_zero]
      linarith) (tvEquivVec d z) (by simpa [U, D, scalarParabolicOpenCylinder] using hz)
  have h0' : scalarParabolicZeroOrderOperator a b (fun _ _ => 0) w z - F z = 0 := by simpa using h0
  linarith

/-- Existence of a classical zero-boundary backward parabolic Dirichlet solution on `(r₀, r₁) × Ω`
given any smooth positive spatial barrier `q` vanishing on `frontier Ω` with `L q ≤ -MF`. -/
theorem exists_classical_backward_dirichlet_zero_source {d : ℕ} (hd : 0 < d) {Ω : Set (Vec d)}
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) (r₀ r₁ lam : ℝ)
    (hr : r₀ < r₁) (hlam : 0 < lam)
    (a : CoefficientField d) (b : ℝ → Vec d → Vec d)
    (ha : IsSmoothCoefficient a) (hb : ContDiff ℝ (⊤ : ℕ∞) (fun z : TimeVelocity d => b z.1 z.2))
    (hlo : HasLowerEllipticity lam a) (F : TimeVelocity d → ℝ) (hF : ContDiff ℝ (⊤ : ℕ∞) F)
    (q : Vec d → ℝ) (hq : ContDiff ℝ (⊤ : ℕ∞) q)
    (hq_pos : ∀ y ∈ Ω, 0 < q y) (hq_bdry : ∀ y ∈ frontier Ω, q y = 0)
    (MF : ℝ) (hMF : 0 ≤ MF)
    (hFB : ∀ z ∈ scalarParabolicClosedCylinder (r₀ - 1) r₁ Ω, |F z| ≤ MF)
    (hq_op : ∀ t ∈ Icc (r₀ - 1) r₁, ∀ y ∈ Ω,
      scalarParabolicZeroOrderOperator a b (fun _ _ => 0) (fun p => q p.2) (t, y) ≤ -MF) :
    ∃ W : TimeVelocity d → ℝ,
      IsClassicalBackwardDirichletSolution r₀ r₁ Ω a b (fun _ _ => 0)
        (fun t y => F (t, y)) (fun _ => 0) (fun _ => 0) W := by
  classical
  have hleft : r₀ - 1 < r₀ := sub_lt_self r₀ zero_lt_one
  obtain ⟨w, hw_c12, hw_pde, hw_time, hw_sp⟩ :=
    exists_rothe_interior_solution hd hΩ hΩb (r₀ - 1) r₁ lam (hleft.trans hr) hlam a b ha hb hlo F hF q hq hq_pos hq_bdry MF hMF hFB hq_op
  let U := scalarParabolicOpenCylinder (r₀ - 1) r₁ Ω
  let D := scalarParabolicOpenCylinder r₀ r₁ Ω
  let W : TimeVelocity d → ℝ := U.piecewise w (fun _ => 0)
  have hU : IsOpen U := isOpen_Ioo.prod hΩ
  have hD : IsOpen D := isOpen_Ioo.prod hΩ
  have hsub : D ⊆ U := prod_mono (Ioo_subset_Ioo hleft.le le_rfl) Subset.rfl
  have hWD : EqOn W w D := fun _ hz => piecewise_eq_of_mem U w (fun _ => 0) (hsub hz)
  have hWc : ContinuousOn W (scalarParabolicClosedCylinder r₀ r₁ Ω) := fun p hp => by
    by_cases hpt : p.1 = r₁
    · have hpW : W p = 0 := piecewise_eq_of_notMem U w (fun _ => 0) fun h => (lt_irrefl r₁) (hpt ▸ h.1.2)
      change Tendsto W (𝓝[scalarParabolicClosedCylinder r₀ r₁ Ω] p) (𝓝 (W p)); rw [hpW]
      refine tendsto_zero_iff_norm_tendsto_zero.2 (squeeze_zero'
        (g := fun z : TimeVelocity d => MF * (r₁ - z.1))
        (Eventually.of_forall fun _ => norm_nonneg _)
        (eventually_nhdsWithin_of_forall fun z hz => by
          by_cases hzU : z ∈ U
          · rw [show W z = w z from piecewise_eq_of_mem U w (fun _ => 0) hzU, Real.norm_eq_abs]; exact hw_time z hzU
          · rw [show W z = 0 from piecewise_eq_of_notMem U w (fun _ => 0) hzU, norm_zero]; exact mul_nonneg hMF (sub_nonneg.2 hz.1.2))
        (by
          have hc : Continuous (fun z : TimeVelocity d => MF * (r₁ - z.1)) := continuous_const.mul (continuous_const.sub continuous_fst)
          simpa only [hpt, sub_self, mul_zero] using (hc.continuousAt (x := p)).continuousWithinAt (s := scalarParabolicClosedCylinder r₀ r₁ Ω) |>.tendsto))
    · by_cases hpy : p.2 ∈ Ω
      · have hpU : p ∈ U := ⟨⟨lt_of_lt_of_le hleft hp.1.1, lt_of_le_of_ne hp.1.2 hpt⟩, hpy⟩
        exact ((hw_c12.continuousOn.continuousAt (hU.mem_nhds hpU)).congr_of_eventuallyEq
          (by filter_upwards [hU.mem_nhds hpU] with _ hz; exact piecewise_eq_of_mem U w (fun _ => 0) hz)).continuousWithinAt
      · have hpf : p.2 ∈ frontier Ω := by rw [hΩ.frontier_eq]; exact ⟨hp.2, hpy⟩
        have hpW : W p = 0 := piecewise_eq_of_notMem U w (fun _ => 0) fun h => hpy h.2
        exact (show ContinuousAt W p by
          change Tendsto W (𝓝 p) (𝓝 (W p)); rw [hpW]
          exact tendsto_zero_iff_norm_tendsto_zero.2 (squeeze_zero (g := fun z : TimeVelocity d => |q z.2|) (fun _ => norm_nonneg _) (fun z => by
            by_cases hzU : z ∈ U
            · rw [show W z = w z from piecewise_eq_of_mem U w (fun _ => 0) hzU, Real.norm_eq_abs]; exact (hw_sp z hzU).trans (le_abs_self _)
            · rw [show W z = 0 from piecewise_eq_of_notMem U w (fun _ => 0) hzU, norm_zero]; exact abs_nonneg _)
            (by simpa only [Function.comp_apply, hq_bdry p.2 hpf, abs_zero] using ((hq.continuous.comp continuous_snd).abs.continuousAt (x := p)).tendsto))).continuousWithinAt
  obtain ⟨hWr, hdt, hdg, hdd⟩ := isScalarC12On_congr_open hD (fun z hz => (hWD hz).symm)
    ⟨hw_c12.continuousOn.mono hsub, fun _ hz => hw_c12.timeSlice_differentiableAt (hsub hz),
     fun _ hz => hw_c12.spatialSlice_contDiffAt (hsub hz), hw_c12.continuousOn_scalarTimeDerivative.mono hsub,
     hw_c12.continuousOn_scalarSpatialGradient.mono hsub, hw_c12.continuousOn_scalarSpatialHessian.mono hsub⟩
  refine ⟨W, hWc, hWr, fun z hz => ?_, fun _ _ => piecewise_eq_of_notMem U w (fun _ => 0) fun h => (lt_irrefl r₁) h.1.2,
    fun z hz => piecewise_eq_of_notMem U w (fun _ => 0) fun h => (hΩ.frontier_eq ▸ hz.2).2 h.2⟩
  have h := hw_pde z (hsub hz)
  simp only [scalarParabolicZeroOrderOperator_apply, zero_mul, add_zero] at h ⊢
  rw [hdt z hz, hdg z hz, hdd z hz]; exact h

end HypoellipticAleksandrov.Parabolic.Dirichlet
