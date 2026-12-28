module

public import Mathlib.Analysis.Calculus.Rademacher
public import RequestProject.BasePoint

/-!
# Reparametrization invariance of the transport (Lemma 10.3, first assertion)

An orientation-preserving Lipschitz change of parameter `τ` with `τ 0 = 0`, `τ L = L`
does not change the endpoint value `V_E = W_E(L)` of the transport.  More precisely, if `W`
is the transport of `γ` then `W ∘ τ` is the transport of `γ ∘ τ`.

The proof follows the paper: the absolutely continuous chain rule and uniqueness.  The only
measure-theoretic input beyond Mathlib's one-dimensional area formula is that a monotone
function has vanishing derivative almost everywhere on the preimage of a null set
(`ae_deriv_eq_zero_of_preimage_null`).
-/

@[expose] public section

open MeasureTheory Set Filter Asymptotics
open scoped ComplexConjugate Real Topology

noncomputable section

namespace PolyaNeumann

/-- If a monotone function takes the same value at `x < b`, its derivative at `x` vanishes. -/
lemma monotone_deriv_eq_zero_of_eq_right {τ : ℝ → ℝ} (hm : Monotone τ) {x b : ℝ} (hxb : x < b)
    (h : τ x = τ b) : deriv τ x = 0 := by
  by_cases hd : DifferentiableAt ℝ τ x
  · have h1 : HasDerivWithinAt τ 0 (Icc x b) x :=
      (hasDerivWithinAt_const x _ (τ x)).congr
        (fun y hy => le_antisymm (h ▸ hm hy.2) (hm hy.1)) rfl
    exact (uniqueDiffOn_Icc hxb x ⟨le_rfl, hxb.le⟩).eq_deriv _
      hd.hasDerivAt.hasDerivWithinAt h1
  · exact deriv_zero_of_not_differentiableAt hd

/-- A monotone function has vanishing derivative at almost every point which it maps into a
given null set. -/
theorem ae_deriv_eq_zero_of_preimage_null {τ : ℝ → ℝ} (hm : Monotone τ) {N : Set ℝ}
    (hN : volume N = 0) : ∀ᵐ s, τ s ∈ N → deriv τ s = 0 := by
  set N' := toMeasurable volume N
  have hN' : volume N' = 0 := by rw [measure_toMeasurable]; exact hN
  set S := {s | DifferentiableAt ℝ τ s} ∩ ({s | deriv τ s ≠ 0} ∩ τ ⁻¹' N')
  have hS : MeasurableSet S :=
    (measurableSet_of_differentiableAt ℝ τ).inter
      (((measurable_deriv τ) (measurableSet_singleton 0)).compl.inter
        (hm.measurable (measurableSet_toMeasurable _ _)))
  have hinj : InjOn τ S := by
    intro x hx y hy hxy
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact hx.2.1 (monotone_deriv_eq_zero_of_eq_right hm h hxy)
    · exact hy.2.1 (monotone_deriv_eq_zero_of_eq_right hm h hxy.symm)
  have hder : ∀ x ∈ S, HasDerivWithinAt τ (deriv τ x) S x :=
    fun x hx => hx.1.hasDerivAt.hasDerivWithinAt
  have himg := lintegral_image_eq_lintegral_abs_deriv_mul hS hder hinj (fun _ => 1)
  have hsub : τ '' S ⊆ N' := by
    rintro _ ⟨x, hx, rfl⟩; exact hx.2.2
  have h0 : ∫⁻ x in S, ENNReal.ofReal |deriv τ x| * 1 = 0 := by
    rw [← himg]
    simp only [lintegral_const, one_mul, Measure.restrict_apply MeasurableSet.univ, univ_inter]
    exact measure_mono_null hsub hN'
  rw [lintegral_eq_zero_iff (by fun_prop)] at h0
  have h1 := (ae_restrict_iff' hS).mp h0
  have hτd : ∀ᵐ s, s ∉ S := by
    filter_upwards [h1] with x hx hxS
    have := hx hxS
    simp only [mul_one, Pi.zero_apply, ENNReal.ofReal_eq_zero] at this
    exact hxS.2.1 (abs_nonpos_iff.mp this)
  filter_upwards [hτd] with s hs hsN
  by_contra hne
  by_cases hd : DifferentiableAt ℝ τ s
  · exact hs ⟨hd, hne, subset_toMeasurable _ _ hsN⟩
  · exact hne (deriv_zero_of_not_differentiableAt hd)

/-- Composition of a function which is Lipschitz on a set `S` with a function having
derivative zero and mapping a neighbourhood into `S` has derivative zero. -/
lemma hasDerivAt_comp_zero_of_lipschitzOnWith {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {g : ℝ → F} {τ : ℝ → ℝ} {S : Set ℝ} {K : NNReal} {x : ℝ}
    (hg : LipschitzOnWith K g S) (hτ : HasDerivAt τ 0 x) (hmap : ∀ᶠ y in 𝓝 x, τ y ∈ S) :
    HasDerivAt (fun y => g (τ y)) 0 x := by
  have hx : τ x ∈ S := hmap.self_of_nhds
  rw [hasDerivAt_iff_isLittleO] at hτ ⊢
  simp only [smul_zero, sub_zero] at hτ ⊢
  refine IsBigO.trans_isLittleO ?_ hτ
  refine IsBigO.of_bound K ?_
  filter_upwards [hmap] with y hy
  rw [← dist_eq_norm, Real.norm_eq_abs, ← Real.dist_eq]
  exact hg.dist_le_mul _ hy _ hx

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
variable {C : ℝ → A} {M L L' : ℝ} {W : ℝ → A} {τ : ℝ → ℝ}

/-- The almost-everywhere chain rule for a Lipschitz curve composed with a monotone Lipschitz
change of parameter. -/
theorem ae_deriv_comp {γ : ℝ → ℂ} {K : NNReal} (hγ : LipschitzWith K γ) {τ : ℝ → ℝ}
    (hm : Monotone τ) {Kτ : NNReal} (hτ : LipschitzWith Kτ τ) :
    ∀ᵐ s, deriv (γ ∘ τ) s = ((deriv τ s : ℝ) : ℂ) * deriv γ (τ s) := by
  have hN := ae_iff.mp (hγ.ae_differentiableAt (μ := volume))
  filter_upwards [hτ.ae_differentiableAt, ae_deriv_eq_zero_of_preimage_null hm hN]
    with s hsd hsN
  by_cases hz : deriv τ s = 0
  · have := hasDerivAt_comp_zero_of_lipschitzOnWith (hγ.lipschitzOnWith (s := univ))
      (hz ▸ hsd.hasDerivAt) (Eventually.of_forall fun _ => mem_univ _)
    rw [show (γ ∘ τ) = fun y => γ (τ y) from rfl, this.deriv, hz]
    simp
  · have hγd : DifferentiableAt ℝ γ (τ s) := by
      by_contra h
      exact hz (hsN h)
    rw [(hγd.hasDerivAt.scomp s hsd.hasDerivAt).deriv, Complex.real_smul]

end PolyaNeumann

end
