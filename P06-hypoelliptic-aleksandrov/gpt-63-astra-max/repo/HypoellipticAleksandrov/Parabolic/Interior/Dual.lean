module
public import Mathlib.Analysis.Convex.Cone.Extension
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.MeasureTheory.Function.AEEqOfIntegral
public import Mathlib.MeasureTheory.Function.L2Space

/-! # A transposition lemma with prescribed pointwise majorant

Hahn–Banach extends the load functional to all of `L²`, dominated by the
weighted `L¹` seminorm. Testing the Riesz representative against indicators
recovers the same majorant almost everywhere. -/

@[expose] public noncomputable section
namespace HypoellipticAleksandrov.Parabolic.Interior
open MeasureTheory Set Filter
open scoped InnerProductSpace

variable {V : Type} [AddCommGroup V] [Module ℝ V]

private theorem extend {X : Type} [AddCommGroup X] [Module ℝ X] (T : V →ₗ[ℝ] X)
    (f : V →ₗ[ℝ] ℝ) (N : X → ℝ) (h0 : N 0 = 0)
    (hm : ∀ c : ℝ, 0 < c → ∀ x, N (c • x) = c * N x)
    (ha : ∀ x y, N (x + y) ≤ N x + N y)
    (h : ∀ v, |f v| ≤ N (T v)) :
    ∃ ℓ : X →ₗ[ℝ] ℝ, (∀ v, ℓ (T v) = f v) ∧ ∀ x, ℓ x ≤ N x := by
  have hs : Function.Surjective T.rangeRestrict := by
    rintro ⟨x, y, hy⟩
    exact ⟨y, Subtype.ext hy⟩
  obtain ⟨g, hg⟩ := T.rangeRestrict.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hs)
  have hi (x : T.range) : T (g x) = x := congrArg Subtype.val (LinearMap.congr_fun hg x)
  obtain ⟨ℓ, he, hb⟩ := exists_extension_of_le_sublinear ⟨T.range, f.comp g⟩ N hm ha
    (fun x => (le_abs_self _).trans ((h (g x)).trans_eq (congrArg N (hi x))))
  refine ⟨ℓ, fun v => (he (T.rangeRestrict v)).trans ?_, hb⟩
  have hx := h (g (T.rangeRestrict v) - v)
  rw [map_sub, map_sub, hi] at hx
  simpa using sub_eq_zero.mp (abs_nonpos_iff.mp (hx.trans_eq (by simp [h0])))

variable {X : Type} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]

/-- A bound tested on a linear family suffices; neither injectivity nor a closed
range assumption on `T` is needed. -/
theorem solve_dominated {B : X → ℝ} (hB : MemLp B 2 μ) (hn : 0 ≤ᵐ[μ] B)
    (T : V →ₗ[ℝ] Lp ℝ 2 μ) (f : V →ₗ[ℝ] ℝ)
    (h : ∀ v, |f v| ≤ ∫ x, B x * |T v x| ∂μ) :
    ∃ u : X → ℝ, Integrable u μ ∧ (∀ᵐ x ∂μ, |u x| ≤ B x) ∧
      ∀ v, (∫ x, u x * T v x ∂μ) = f v := by
  let N (y : Lp ℝ 2 μ) := ∫ x, B x * |y x| ∂μ
  have hN (y : Lp ℝ 2 μ) : Integrable (fun x => B x * |y x|) μ :=
    hB.integrable_mul (Lp.memLp y).norm
  obtain ⟨ℓ, he, hb⟩ := extend T f N (by
    apply integral_eq_zero_of_ae
    filter_upwards [Lp.coeFn_zero ℝ 2 μ] with x hx
    rw [hx]; simp) (by
    intro c hc y
    unfold N
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_smul c y] with x hx
    simp [hx, abs_mul, abs_of_pos hc, mul_left_comm]) (by
    intro y z
    unfold N
    rw [← integral_add (hN y) (hN z)]
    apply integral_mono_ae (hN _) ((hN y).add (hN z))
    filter_upwards [Lp.coeFn_add y z, hn] with x hx hxB
    simp only [hx, Pi.add_apply, ← mul_add]
    exact mul_le_mul_of_nonneg_left (abs_add_le _ _) hxB) h
  have hℓ (y : Lp ℝ 2 μ) : |ℓ y| ≤ N y := by
    have hneg : N (-y) = N y := by
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_neg y] with x hx
      rw [hx]; simp
    exact abs_le'.mpr ⟨hb y, by simpa [hneg] using hb (-y)⟩
  have hbnd (y : Lp ℝ 2 μ) : ‖ℓ y‖ ≤ ‖hB.toLp B‖ * ‖y‖ := by
    let z := (Lp.memLp y).norm.toLp _
    have hz : ‖z‖ = ‖y‖ := by
      unfold z
      rw [Lp.norm_toLp, eLpNorm_norm _ (Lp.memLp y).aestronglyMeasurable, Lp.norm_def]
    have hN' : N y = ⟪z, hB.toLp B⟫_ℝ := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [hB.coeFn_toLp, (Lp.memLp y).norm.coeFn_toLp] with x hx hy
      unfold z; rw [hx, hy]; simp
    rw [Real.norm_eq_abs]
    refine (hℓ y).trans ?_
    rw [hN', mul_comm, ← hz]
    exact (le_abs_self _).trans (norm_inner_le_norm (𝕜 := ℝ) z _)
  obtain ⟨u, hu⟩ := (InnerProductSpace.toDual ℝ (Lp ℝ 2 μ)).surjective (ℓ.mkContinuous _ hbnd)
  have hdual (y) : ⟪u, y⟫_ℝ = ℓ y := by rw [← InnerProductSpace.toDual_apply_apply, hu]; rfl
  have hi := (Lp.memLp u).integrable (by norm_num)
  refine ⟨u, hi, ?_, fun v => ?_⟩
  · have hs (s) (hs : MeasurableSet s) (hf : μ s < ⊤) : |∫ x in s, u x ∂μ| ≤ ∫ x in s, B x ∂μ := by
      rw [← L2.inner_indicatorConstLp_one hs hf.ne, real_inner_comm, hdual]
      refine (hℓ _).trans_eq ?_
      rw [← integral_indicator hs]
      apply integral_congr_ae
      filter_upwards [indicatorConstLp_coeFn (p := 2) (hs := hs) (hμs := hf.ne) (c := (1 : ℝ))] with x hx
      by_cases hxs : x ∈ s <;> simp [hx, hxs]
    have hbi := hB.integrable (by norm_num)
    have hl := ae_le_of_forall_setIntegral_le hi.neg hbi fun s hs' hf => by
      simp only [Pi.neg_apply, integral_neg]
      exact (neg_le_abs _).trans (hs s hs' hf)
    have hh := ae_le_of_forall_setIntegral_le hi hbi fun s hs' hf =>
      (le_abs_self _).trans (hs s hs' hf)
    filter_upwards [hl, hh] with x hx hy using abs_le'.mpr ⟨hy, hx⟩
  · rw [← he, ← hdual, real_inner_comm, L2.inner_def]
    simp

end HypoellipticAleksandrov.Parabolic.Interior
