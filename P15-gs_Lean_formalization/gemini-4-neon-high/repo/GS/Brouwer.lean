module

public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.BumpFunction.SmoothApprox
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Metric MeasureTheory
open scoped BigOperators Topology ContDiff InnerProductSpace Matrix

namespace GS.Brouwer

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

lemma exists_smooth_retraction {n : ℕ}
    (r : C(closedBall (0 : E n) 1, sphere (0 : E n) 1))
    (hr : ∀ x : sphere (0 : E n) 1, r ⟨x.1, sphere_subset_closedBall x.2⟩ = x) :
    ∃ g : E n → E n,
      (∀ x ∈ closedBall (0 : E n) 1, ContDiffAt ℝ ∞ g x) ∧
      (∀ x ∈ closedBall (0 : E n) 1, ‖g x‖ = 1) ∧
      (∀ x ∈ sphere (0 : E n) 1, g x = x) := by
  let clamp : E n → closedBall (0 : E n) 1 := fun x =>
    ⟨(max 1 (2 * ‖x‖))⁻¹ • ((2 : ℝ) • x), by
      have hm : 0 < max 1 (2 * ‖x‖) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
      rw [mem_closedBall_zero_iff, norm_smul, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr hm.le), Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
        ← div_eq_inv_mul]
      exact (div_le_one hm).mpr (le_max_right _ _)⟩
  let r₁ : E n → E n := fun x => (r (clamp x)).1
  have hr₁_cont : Continuous r₁ := continuous_subtype_val.comp <| r.continuous.comp <|
    ((Continuous.inv₀ (continuous_const.max (continuous_const.mul continuous_norm)) fun x =>
      (lt_of_lt_of_le zero_lt_one (le_max_left _ _)).ne').smul (continuous_id.const_smul (2 : ℝ))).subtype_mk _
  have hr₁_norm : ∀ x, ‖r₁ x‖ = 1 := fun x => mem_sphere_zero_iff_norm.mp (r (clamp x)).2
  have hr₁_outer : ∀ x, 1 / 2 ≤ ‖x‖ → r₁ x = ‖x‖⁻¹ • x := fun x hx => by
    have hpos : 0 < ‖x‖ := by linarith
    have hcl : (clamp x).1 = ‖x‖⁻¹ • x := by
      simp only [clamp, max_eq_right (by linarith : (1 : ℝ) ≤ 2 * ‖x‖), smul_smul]
      congr 1; field_simp [hpos.ne']
    have hmem : ‖x‖⁻¹ • x ∈ sphere (0 : E n) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne']
    simpa [r₁, show clamp x = ⟨‖x‖⁻¹ • x, sphere_subset_closedBall hmem⟩ from Subtype.ext hcl] using
      congrArg Subtype.val (hr ⟨‖x‖⁻¹ • x, hmem⟩)
  obtain ⟨δ, hδ, huc⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_closedBall (0 : E n) 2).uniformContinuousOn_of_continuous hr₁_cont.continuousOn) (1 / 4) (by norm_num)
  obtain ⟨p, hp_cd, hp_dist⟩ := hr₁_cont.exists_contDiff_dist_le_of_forall_mem_ball_dist_le (lt_min one_pos hδ)
  have hp_approx : ∀ x ∈ closedBall (0 : E n) 1, ‖p x - r₁ x‖ ≤ 1 / 4 := fun x hx => by
    rw [← dist_eq_norm]
    refine hp_dist x (1 / 4) fun y hy => (huc y ?_ x (closedBall_subset_closedBall (by norm_num) hx)
      ((mem_ball.mp hy).trans_le (min_le_right _ _))).le
    rw [mem_closedBall_zero_iff]
    have h1 : ‖y - x‖ < 1 := by simpa [dist_eq_norm] using (mem_ball.mp hy).trans_le (min_le_left _ _)
    have := norm_add_le (y - x) x; simp only [sub_add_cancel] at this; linarith [mem_closedBall_zero_iff.mp hx]
  let bump : ContDiffBump (0 : ℝ) := ⟨36 / 100, 64 / 100, by norm_num, by norm_num⟩
  let ψ : E n → ℝ := fun x => bump (‖x‖ ^ 2)
  have hψ_cd : ContDiff ℝ ∞ ψ := bump.contDiff.comp (contDiff_id.norm_sq ℝ)
  let q : E n → E n := fun x => ψ x • p x + (1 - ψ x) • (‖x‖⁻¹ • x)
  have hψ_one : ∀ x, ‖x‖ ≤ 6 / 10 → ψ x = 1 := fun x hx => bump.one_of_mem_closedBall <| by
    rw [mem_closedBall_zero_iff, Real.norm_of_nonneg (sq_nonneg _)]; dsimp [bump]; nlinarith [norm_nonneg x]
  have hψ_zero : ∀ x, 8 / 10 ≤ ‖x‖ → ψ x = 0 := fun x hx => bump.zero_of_le_dist <| by
    rw [dist_zero_right, Real.norm_of_nonneg (sq_nonneg _)]; dsimp [bump]; nlinarith [norm_nonneg x]
  have hq_cd : ContDiff ℝ ∞ q := contDiff_iff_contDiffAt.mpr fun x => by
    by_cases hx : ‖x‖ < 55 / 100
    · refine hp_cd.contDiffAt.congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hx] with y hy
      simp [q, hψ_one y (by linarith)]
    · have hne : x ≠ 0 := fun h => by simp [h] at hx
      exact (hψ_cd.contDiffAt.smul hp_cd.contDiffAt).add ((contDiffAt_const.sub hψ_cd.contDiffAt).smul
        (((contDiffAt_id.norm ℝ hne).inv (norm_ne_zero_iff.mpr hne)).smul contDiffAt_id))
  have hq_pos : ∀ x ∈ closedBall (0 : E n) 1, 0 < ‖q x‖ := fun x hx => by
    have hnear : ‖q x - r₁ x‖ ≤ 1 / 4 := by
      by_cases h5 : ‖x‖ ≤ 1 / 2
      · simpa [q, hψ_one x (by linarith)] using hp_approx x hx
      · have hdiff : q x - r₁ x = ψ x • (p x - r₁ x) := by
          simp only [q, hr₁_outer x (by linarith), sub_smul, one_smul, smul_sub]; abel
        rw [hdiff, norm_smul, Real.norm_of_nonneg bump.nonneg]
        exact (mul_le_of_le_one_left (norm_nonneg _) bump.le_one).trans (hp_approx x hx)
    have := norm_sub_norm_le (r₁ x) (q x); rw [norm_sub_rev, hr₁_norm] at this; linarith
  refine ⟨fun x => ‖q x‖⁻¹ • q x, fun x hx => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · exact ((hq_cd.contDiffAt.norm ℝ (norm_ne_zero_iff.mp (hq_pos x hx).ne')).inv (hq_pos x hx).ne').smul hq_cd.contDiffAt
  · have hp := hq_pos x hx
    simp [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hp.le), inv_mul_cancel₀ hp.ne']
  · have hx1 : ‖x‖ = 1 := mem_sphere_zero_iff_norm.mp hx
    simp [q, hψ_zero x (by linarith), hx1]

lemma det_fderiv_of_norm_eq_one {n : ℕ} {g : E n → E n} {x : E n}
    (hg_diff : DifferentiableAt ℝ g x) (hg_norm : ∀ᶠ y in 𝓝 x, ‖g y‖ = 1) :
    (fderiv ℝ g x).det = 0 := by
  have hsq : (fun y => inner ℝ (g y) (g y)) =ᶠ[𝓝 x] fun _ => (1 : ℝ) :=
    hg_norm.mono fun y hy => by dsimp only; rw [real_inner_self_eq_norm_sq, hy, one_pow]
  have heq := (hg_diff.hasFDerivAt.inner ℝ hg_diff.hasFDerivAt).unique
    ((hasFDerivAt_const (𝕜 := ℝ) (1 : ℝ) x).congr_of_eventuallyEq hsq)
  rw [ContinuousLinearMap.det, LinearMap.det_eq_zero_iff_ker_ne_bot]
  intro hbot
  obtain ⟨v, hv⟩ := LinearMap.injective_iff_surjective.mp (LinearMap.ker_eq_bot.mp hbot) (g x)
  have h0 := congrArg (fun L : E n →L[ℝ] ℝ => L v) heq
  simp [show fderiv ℝ g x v = g x from hv, hg_norm.self_of_nhds] at h0

theorem no_sphere_retraction (n : ℕ) :
    ¬ ∃ r : C(closedBall (0 : E n) 1, sphere (0 : E n) 1),
      ∀ x : sphere (0 : E n) 1, r ⟨x.1, sphere_subset_closedBall x.2⟩ = x := by
  rintro ⟨r, hr⟩
  by_cases hn : n = 0
  · subst hn
    have h0 : ‖(r ⟨0, mem_closedBall_self zero_le_one⟩).1‖ = 1 :=
      mem_sphere_zero_iff_norm.mp (r ⟨0, mem_closedBall_self zero_le_one⟩).2
    rw [show (r ⟨0, mem_closedBall_self zero_le_one⟩).1 = 0 by ext i; exact Fin.elim0 i] at h0; simp at h0
  obtain ⟨g, hg_cd, hg_norm, hg_id⟩ := exists_smooth_retraction r hr
  let u : E n → E n := fun x => g x - x
  let B : Set (E n) := closedBall 0 1
  let U : Set (E n) := ball 0 1
  have hu_cd : ∀ x ∈ B, ContDiffAt ℝ ∞ u x := fun x hx => (hg_cd x hx).sub contDiffAt_id
  have hu_diff : ∀ x ∈ B, DifferentiableAt ℝ u x := fun x hx => (hu_cd x hx).differentiableAt (by simp)
  obtain ⟨xM, -, hxM⟩ := (isCompact_closedBall (0 : E n) 1).exists_isMaxOn ⟨0, mem_closedBall_self zero_le_one⟩
    fun x hx => ((hu_cd x hx).continuousAt_fderiv (by simp)).norm.continuousWithinAt
  let M : ℝ := max 1 (‖fderiv ℝ u xM‖ + 1)
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hM_bound : ∀ x ∈ B, ‖fderiv ℝ u x‖ < M := fun x hx =>
    (hxM hx).trans_lt ((lt_add_one _).trans_le (le_max_right _ _))
  let f : ℝ → E n → E n := fun t x => x + t • u x
  have hf_fderiv : ∀ t x, x ∈ B →
      HasFDerivAt (f t) (ContinuousLinearMap.id ℝ (E n) + t • fderiv ℝ u x) x := fun t x hx =>
    (hasFDerivAt_id x).add ((hu_diff x hx).hasFDerivAt.const_smul t)
  have hf_cd : ∀ t x, x ∈ B → ContDiffAt ℝ ∞ (f t) x := fun t x hx =>
    contDiffAt_id.add ((hu_cd x hx).const_smul t)
  let b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  let A : E n → Matrix (Fin n) (Fin n) ℝ := fun x => LinearMap.toMatrix b b (fderiv ℝ u x).toLinearMap
  have hA_cont : ∀ i j, ContinuousOn (fun x => A x i j) B := fun i j x hx => by
    simpa [A, LinearMap.toMatrix_apply, b, EuclideanSpace.basisFun_repr, Function.comp_def] using
      ((PiLp.continuous_apply 2 (fun _ : Fin n => ℝ) i).continuousAt.comp
        ((ContinuousLinearMap.apply ℝ (E n) (b j)).continuous.continuousAt.comp
          ((hu_cd x hx).continuousAt_fderiv (by simp)))).continuousWithinAt
  let coeff (σ : Equiv.Perm (Fin n)) (s : Finset (Fin n)) (x : E n) : ℝ :=
    (Equiv.Perm.sign σ : ℝ) * (∏ i ∈ s, (1 : Matrix (Fin n) (Fin n) ℝ) (σ i) i) *
      ∏ i ∈ Finset.univ \ s, A x (σ i) i
  have hdet_eq : ∀ x t, (ContinuousLinearMap.id ℝ (E n) + t • fderiv ℝ u x).det =
      ∑ σ : Equiv.Perm (Fin n), ∑ s ∈ Finset.univ.powerset, t ^ (Finset.univ \ s).card * coeff σ s x := fun x t => by
    rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix b,
      show LinearMap.toMatrix b b (ContinuousLinearMap.id ℝ (E n) + t • fderiv ℝ u x).toLinearMap = 1 + t • A x by
        simp [A, map_add, map_smul], Matrix.det_apply']
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp_rw [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Finset.prod_add, Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ => by rw [Finset.prod_mul_distrib, Finset.prod_const]; simp [coeff]; ring
  have hc_int : ∀ σ s, IntegrableOn (coeff σ s) U volume := fun σ s =>
    ((continuousOn_const.mul (continuousOn_finsetProd _ fun i _ => hA_cont (σ i) i)).integrableOn_compact
      (isCompact_closedBall 0 1)).mono_set ball_subset_closedBall
  have hLinj : ∀ x ∈ B, ∀ s : ℝ, 0 ≤ s → s * M < 1 →
      Function.Injective (ContinuousLinearMap.id ℝ (E n) + s • fderiv ℝ u x) := fun x hx s hs0 hsM => by
    rw [injective_iff_map_eq_zero]; intro v hv
    have h1 : ‖v‖ = ‖s • fderiv ℝ u x v‖ := by
      have hvn : v = -(s • fderiv ℝ u x v) := eq_neg_of_add_eq_zero_left hv
      conv_lhs => rw [hvn]; rw [norm_neg]
    have h2 : ‖s • fderiv ℝ u x v‖ ≤ (s * M) * ‖v‖ := by
      rw [norm_smul, Real.norm_of_nonneg hs0, mul_assoc]
      exact mul_le_mul_of_nonneg_left (((fderiv ℝ u x).le_opNorm v).trans
        (mul_le_mul_of_nonneg_right (hM_bound x hx).le (norm_nonneg v))) hs0
    exact norm_eq_zero.mp (by nlinarith [norm_nonneg v])
  have hvol_eq : ∀ t : ℝ, 0 ≤ t → t < M⁻¹ →
      ∫ x in U, (ContinuousLinearMap.id ℝ (E n) + t • fderiv ℝ u x).det = volume.real U := by
    intro t ht0 htM
    have ht1 : t < 1 := htM.trans_le (inv_le_one_of_one_le₀ (le_max_left _ _))
    have htM_lt : t * M < 1 := (lt_div_iff₀ hM_pos).mp (by simpa [one_div] using htM)
    have hinj : InjOn (f t) B := fun x hx y hy hxy => by
      have hlip := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
        (fun z hz => hu_diff z hz) (fun z hz => (hM_bound z hz).le) (convex_closedBall 0 1) hx hy
      have hdiff : x - y = -(t • (u x - u y)) := by
        dsimp only [f] at hxy
        calc x - y = (x + t • u x) - (y + t • u y) - (t • u x - t • u y) := by abel
          _ = -(t • (u x - u y)) := by rw [hxy, sub_self, zero_sub, ← smul_sub]
      have hnorm : ‖x - y‖ ≤ (t * M) * ‖x - y‖ := by
        calc ‖x - y‖ = t * ‖u x - u y‖ := by rw [hdiff, norm_neg, norm_smul, Real.norm_of_nonneg ht0]
          _ ≤ t * (M * ‖x - y‖) := mul_le_mul_of_nonneg_left (by simpa [norm_sub_rev] using hlip) ht0
          _ = (t * M) * ‖x - y‖ := by ring
      exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (x - y)]))
    have hft_U : MapsTo (f t) U U := fun x hx => by
      have hx1 : ‖x‖ < 1 := mem_ball_zero_iff.mp hx
      have hfeq : f t x = (1 - t) • x + t • g x := by simp only [f, u, smul_sub, sub_smul, one_smul]; abel
      rw [mem_ball_zero_iff, hfeq]
      calc ‖(1 - t) • x + t • g x‖ ≤ ‖(1 - t) • x‖ + ‖t • g x‖ := norm_add_le _ _
        _ = (1 - t) * ‖x‖ + t * 1 := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg ht0,
              hg_norm x (ball_subset_closedBall hx)]
        _ < 1 := by nlinarith
    have hft_open : IsOpen (f t '' U) := isOpen_iff_mem_nhds.mpr <| by
      rintro y ⟨x, hxU, rfl⟩
      have hxB : x ∈ B := ball_subset_closedBall hxU
      let Le : E n ≃L[ℝ] E n := (LinearEquiv.ofBijective (ContinuousLinearMap.id ℝ (E n) + t • fderiv ℝ u x).toLinearMap
        ⟨hLinj x hxB t ht0 htM_lt, LinearMap.injective_iff_surjective.mp (hLinj x hxB t ht0 htM_lt)⟩).toContinuousLinearEquiv
      have hfdLe : HasFDerivAt (f t) (Le : E n →L[ℝ] E n) x :=
        (hf_fderiv t x hxB).congr_fderiv (ContinuousLinearMap.ext fun _ => rfl)
      let e := (hf_cd t x hxB).toOpenPartialHomeomorph (f t) hfdLe (by simp)
      refine Filter.mem_of_superset ((e.isOpen_image_of_subset_source (e.open_source.inter isOpen_ball)
        inter_subset_left).mem_nhds ⟨x, ⟨(hf_cd t x hxB).mem_toOpenPartialHomeomorph_source hfdLe (by simp), hxU⟩, rfl⟩) ?_
      rintro z ⟨w, ⟨_, hwU⟩, rfl⟩; exact ⟨w, hwU, rfl⟩
    have hft_closed_U : f t '' U = (f t '' B) ∩ U := by
      ext y; refine ⟨fun ⟨x, hxU, hx⟩ => ⟨⟨x, ball_subset_closedBall hxU, hx⟩, hx ▸ hft_U hxU⟩, ?_⟩
      rintro ⟨⟨x, hxB, rfl⟩, hyU⟩
      refine ⟨x, ?_, rfl⟩
      rcases lt_or_eq_of_le (mem_closedBall_zero_iff.mp hxB) with hlt | heq
      · exact mem_ball_zero_iff.mpr hlt
      · have : f t x = x := by simp [f, u, hg_id x (mem_sphere_zero_iff_norm.mpr heq)]
        have hlt1 : ‖f t x‖ < 1 := mem_ball_zero_iff.mp hyU
        rw [this, heq] at hlt1; linarith
    have hft_surj : f t '' U = U := by
      have hcl_B : IsClosed (f t '' B) := ((isCompact_closedBall 0 1).image_of_continuousOn
        fun x hx => (hf_cd t x hx).continuousAt.continuousWithinAt).isClosed
      have hclopen : IsClopen {y : U | y.1 ∈ f t '' U} :=
        ⟨by rw [show {y : U | y.1 ∈ f t '' U} = Subtype.val ⁻¹' (f t '' B) by ext ⟨y, hy⟩; simp [hft_closed_U]]
            exact hcl_B.preimage continuous_subtype_val, hft_open.preimage continuous_subtype_val⟩
      have : PreconnectedSpace U := isPreconnected_iff_preconnectedSpace.mp (convex_ball (0 : E n) 1).isPreconnected
      have hall := hclopen.eq_univ ⟨⟨f t 0, hft_U (mem_ball_self zero_lt_one)⟩, ⟨0, mem_ball_self zero_lt_one, rfl⟩⟩
      exact Set.Subset.antisymm (fun y hy => (hft_closed_U ▸ hy).2) fun y hy => by
        have : (⟨y, hy⟩ : U) ∈ ({z : U | z.1 ∈ f t '' U} : Set U) := by rw [hall]; trivial
        exact this
    have hdet_pos : ∀ x ∈ U, 0 < (ContinuousLinearMap.id ℝ (E n) + t • fderiv ℝ u x).det := fun x hx => by
      by_contra hle; push Not at hle
      let d : ℝ → ℝ := fun s => (ContinuousLinearMap.id ℝ (E n) + s • fderiv ℝ u x).det
      obtain ⟨s, hs, hQs⟩ := intermediate_value_Icc' ht0
        (show Continuous d by simp_rw [d, hdet_eq]; fun_prop).continuousOn
        (⟨hle, by simp [d, ContinuousLinearMap.det]⟩ : (0 : ℝ) ∈ Icc (d t) (d 0))
      exact (LinearMap.det_eq_zero_iff_ker_ne_bot.mp hQs)
        (LinearMap.ker_eq_bot.mpr (hLinj x (ball_subset_closedBall hx) s hs.1 (by nlinarith [hs.2])))
    have hcov := integral_image_eq_integral_abs_det_fderiv_smul (μ := volume)
      (f := f t) (f' := fun x => ContinuousLinearMap.id ℝ (E n) + t • fderiv ℝ u x)
      isOpen_ball.measurableSet (fun x hx => (hf_fderiv t x (ball_subset_closedBall hx)).hasFDerivWithinAt)
      (hinj.mono ball_subset_closedBall) (fun _ => (1 : ℝ))
    rw [hft_surj] at hcov; simp only [smul_eq_mul, mul_one, setIntegral_const] at hcov
    rw [hcov]; exact setIntegral_congr_fun isOpen_ball.measurableSet fun x hx => (abs_of_pos (hdet_pos x hx)).symm
  let P : Polynomial ℝ := ∑ σ : Equiv.Perm (Fin n), ∑ s ∈ Finset.univ.powerset,
    Polynomial.monomial (Finset.univ \ s).card (∫ x in U, coeff σ s x)
  have hP_eval : ∀ t, P.eval t = ∫ x in U, (ContinuousLinearMap.id ℝ (E n) + t • fderiv ℝ u x).det := fun t => by
    simp_rw [hdet_eq]
    rw [integral_finsetSum _ fun _ _ => integrable_finsetSum _ fun _ _ => (hc_int _ _).const_mul _]
    simp_rw [integral_finsetSum _ fun _ _ => (hc_int _ _).const_mul _, integral_const_mul]
    simp [P, Polynomial.eval_finsetSum, mul_comm]
  have hP_const : P = Polynomial.C (volume.real U) := sub_eq_zero.mp <|
    Polynomial.eq_zero_of_infinite_isRoot _ <| (Set.Ioo_infinite (inv_pos.mpr hM_pos)).mono fun t ht => by
      simp only [Set.mem_ofPred_eq, Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_C,
        sub_eq_zero, hP_eval t]; exact hvol_eq t ht.1.le ht.2
  have hP1_zero : P.eval 1 = 0 := by
    rw [hP_eval 1, setIntegral_congr_fun isOpen_ball.measurableSet fun x hx => ?_, integral_zero]
    have hfd_g : HasFDerivAt g (ContinuousLinearMap.id ℝ (E n) + (1 : ℝ) • fderiv ℝ u x) x := by
      rw [show g = f 1 by funext y; simp [f, u]]; exact hf_fderiv 1 x (ball_subset_closedBall hx)
    rw [← hfd_g.fderiv]
    exact det_fderiv_of_norm_eq_one hfd_g.differentiableAt
      (Filter.mem_of_superset (isOpen_ball.mem_nhds hx) fun y hy => hg_norm y (ball_subset_closedBall hy))
  have hvol_pos : 0 < volume.real U :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume (0 : E n) zero_lt_one).ne' measure_ball_lt_top.ne
  rw [hP_const, Polynomial.eval_C] at hP1_zero; linarith

end GS.Brouwer
