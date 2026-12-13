/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.FourPoint.BPZ.GCutoff
public import DOZZ.FourPoint.BPZ.MomentLimitC

@[expose] public noncomputable section

section

/-! # The four-point Ward identity for the rational function `g(x) = x (x − 1)/(z − x)`

For a real-linear functional `ℓ : ℂ →L[ℝ] ℝ` (for instance `Re` or `Im`) we apply the extension
theorem `bpz_fourPoint_ward_extend` to the test function `φ = ℓ ∘ g`, which has a simple pole at
`z` and is approximated by the compactly supported smooth truncations
`φₙ = ℓ (g χₙ)` of `GCutoff`.

* `bpz_g_fderiv_bound` : `|∂_v (ℓ g · k̃)| ≤ A (1 + |x − z|^{-2}) k̃`;
* `bpz_g_kern_bound` : `|(ℓ g(x) − ℓ g(y)) K_v(x − y)| ≤ A (1 + |x − z|^{-2} + |y − z|^{-2})`;
* `bpz_fourPoint_ward_g` : the Ward identity for `ℓ ∘ g`.

The truncations satisfy the same two bounds with a constant independent of `n`. -/

open MeasureTheory _root_.ProbabilityTheory Filter Topology
open scoped _root_.ENNReal _root_.NNReal

namespace DOZZ.Proofs

variable {γ χ α₁ α₂ α₃ : ℝ}

/-! ### Elementary facts -/

/-- The test function `ℓ ∘ g` is measurable. -/
theorem bpzWardG_measurable (z : ℂ) (ℓ : ℂ →L[ℝ] ℝ) : Measurable (fun x => ℓ (bpzG z x)) := by
  have h : Measurable (bpzG z) := by
    unfold bpzG
    fun_prop
  fun_prop

/-- The truncation `ℓ (g χₙ)` is `C¹`. -/
theorem bpzWardG_contDiff (z : ℂ) (n : ℕ) (ℓ : ℂ →L[ℝ] ℝ) :
    ContDiff ℝ 1 (fun x => ℓ (bpzG z x * bpzCutoffSeq z n x)) :=
  ℓ.contDiff.comp ((contDiff_bpzG_mul_cutoff z n).of_le (by simp))

/-- The support of the truncation lies in the support of the cutoff. -/
theorem bpzWardG_support_subset (z : ℂ) (n : ℕ) (ℓ : ℂ →L[ℝ] ℝ) :
    Function.support (fun x => ℓ (bpzG z x * bpzCutoffSeq z n x)) ⊆
      tsupport (bpzCutoffSeq z n) := by
  intro x hx
  refine subset_tsupport _ ?_
  intro h0
  apply hx
  simp [h0]

/-- The truncation `ℓ (g χₙ)` has compact support. -/
theorem bpzWardG_hasCompactSupport (z : ℂ) (n : ℕ) (ℓ : ℂ →L[ℝ] ℝ) :
    HasCompactSupport (fun x => ℓ (bpzG z x * bpzCutoffSeq z n x)) :=
  (hasCompactSupport_bpzCut (Nat.cast_add_one_pos n) z).mono' (bpzWardG_support_subset z n ℓ)

/-- The truncation `ℓ (g χₙ)` is supported away from `0`, `1`, `z`. -/
theorem bpzWardG_tsupport_subset (z : ℂ) (n : ℕ) (ℓ : ℂ →L[ℝ] ℝ) :
    tsupport (fun x => ℓ (bpzG z x * bpzCutoffSeq z n x)) ⊆ bpzRegular z :=
  (closure_minimal (bpzWardG_support_subset z n ℓ) (isClosed_tsupport _)).trans
    (tsupport_bpzCut_subset_reg (Nat.cast_add_one_pos n) z)

/-- Near every regular point the truncations eventually agree with `ℓ ∘ g`. -/
theorem bpzWardG_eventually_eq (z : ℂ) (ℓ : ℂ →L[ℝ] ℝ) {x : ℂ} (hx : x ∈ bpzRegular z) :
    ∀ᶠ n in atTop, (fun x => ℓ (bpzG z x * bpzCutoffSeq z n x)) =ᶠ[𝓝 x]
      fun x => ℓ (bpzG z x) := by
  /- The cutoffs equal `1` near any fixed point of the regular region, for `n` large. -/
  have bpzCutoffSeq_eventually_eq_one : ∀ᶠ n in atTop, bpzCutoffSeq z n =ᶠ[𝓝 x] fun _ => 1 := by
    obtain ⟨R, hR⟩ := bpzCut_eventuallyEq_one hx
    obtain ⟨N, hN⟩ := exists_nat_gt R
    filter_upwards [eventually_ge_atTop N] with n hn
    refine hR _ ?_
    have : (N : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  filter_upwards [bpzCutoffSeq_eventually_eq_one] with n hn
  filter_upwards [hn] with y hy
  simp [hy]

/-! ### The gradient bound -/

/-- The pointwise gradient bound for a product `ℓ (F y) · k̃ y`, in terms of a bound `B₁` for the
quantity `‖F x‖ (1/‖x − z‖ + 1/‖x‖ + 1/‖x − 1‖)` and a bound `B₂` for the gradient of `F`. -/
theorem bpzWardG_abs_fderiv_le {z x : ℂ} (hx : x ∈ bpzRegular z) (ℓ : ℂ →L[ℝ] ℝ) (v : ℂ)
    {F : ℂ → ℂ} (hF : DifferentiableAt ℝ F x) {B₁ B₂ : ℝ}
    (hB₁ : ‖F x‖ / ‖x - z‖ + ‖F x‖ / ‖x‖ + ‖F x‖ / ‖x - 1‖ ≤ B₁)
    (hB₂ : ‖fderiv ℝ F x‖ ≤ B₂) :
    |fderiv ℝ (fun y => ℓ (F y) * bpzTildeWeight γ χ α₁ α₂ z y) x v| ≤
      ‖ℓ‖ * ‖v‖ * ((|γ * χ| + |γ * α₁| + |γ * α₂|) * B₁ + B₂) *
        bpzTildeWeight γ χ α₁ α₂ z x := by
  obtain ⟨L, hL, -, hLn⟩ :=
    bpz_tildeWeight_hasFDerivAt (γ := γ) (χ := χ) (α₁ := α₁) (α₂ := α₂) hx
  have hℓF : HasFDerivAt (fun y => ℓ (F y)) (ℓ.comp (fderiv ℝ F x)) x :=
    ℓ.hasFDerivAt.comp x hF.hasFDerivAt
  have hprod : HasFDerivAt (fun y => ℓ (F y) * bpzTildeWeight γ χ α₁ α₂ z y)
      (ℓ (F x) • L + bpzTildeWeight γ χ α₁ α₂ z x • ℓ.comp (fderiv ℝ F x)) x := hℓF.mul hL
  simp only [hprod.fderiv, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    smul_eq_mul]
  set t : ℝ := bpzTildeWeight γ χ α₁ α₂ z x with ht
  have ht0 : 0 ≤ t := bpzTildeWeight_nonneg z x
  set S : ℝ := |γ * χ| / ‖x - z‖ + |γ * α₁| / ‖x‖ + |γ * α₂| / ‖x - 1‖ with hS
  set C : ℝ := |γ * χ| + |γ * α₁| + |γ * α₂| with hC
  have hFS : ‖F x‖ * S ≤ C * B₁ := by
    have e : ‖F x‖ * S = |γ * χ| * (‖F x‖ / ‖x - z‖) + |γ * α₁| * (‖F x‖ / ‖x‖) +
        |γ * α₂| * (‖F x‖ / ‖x - 1‖) := by
      ring
    have ha : 0 ≤ ‖F x‖ / ‖x - z‖ := by positivity
    have hb : 0 ≤ ‖F x‖ / ‖x‖ := by positivity
    have hc : 0 ≤ ‖F x‖ / ‖x - 1‖ := by positivity
    have hp : 0 ≤ |γ * χ| := abs_nonneg _
    have hq : 0 ≤ |γ * α₁| := abs_nonneg _
    have hr : 0 ≤ |γ * α₂| := abs_nonneg _
    have h1 : |γ * χ| * (‖F x‖ / ‖x - z‖) + |γ * α₁| * (‖F x‖ / ‖x‖) +
        |γ * α₂| * (‖F x‖ / ‖x - 1‖) ≤
        C * (‖F x‖ / ‖x - z‖ + ‖F x‖ / ‖x‖ + ‖F x‖ / ‖x - 1‖) := by
      linarith [mul_nonneg hq ha, mul_nonneg hr ha, mul_nonneg hp hb, mul_nonneg hr hb,
        mul_nonneg hp hc, mul_nonneg hq hc]
    exact e ▸ h1.trans (mul_le_mul_of_nonneg_left hB₁ (by positivity))
  have hℓ1 : |ℓ (F x)| ≤ ‖ℓ‖ * ‖F x‖ := by
    have := ℓ.le_opNorm (F x)
    rwa [Real.norm_eq_abs] at this
  have hL1 : |L v| ≤ ‖L‖ * ‖v‖ := by
    have := L.le_opNorm v
    rwa [Real.norm_eq_abs] at this
  have hℓ2 : |ℓ (fderiv ℝ F x v)| ≤ ‖ℓ‖ * (‖fderiv ℝ F x‖ * ‖v‖) := by
    have h1 := ℓ.le_opNorm (fderiv ℝ F x v)
    have h2 := (fderiv ℝ F x).le_opNorm v
    rw [Real.norm_eq_abs] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left h2 (norm_nonneg _))
  have hLt : ‖L‖ ≤ t * S := hLn
  refine le_trans (abs_add_le _ _) ?_
  rw [abs_mul, abs_mul, abs_of_nonneg ht0]
  refine le_trans (add_le_add (mul_le_mul hℓ1 hL1 (abs_nonneg _) (by positivity))
    (mul_le_mul_of_nonneg_left hℓ2 ht0)) ?_
  trans (‖ℓ‖ * ‖F x‖) * ((t * S) * ‖v‖) + t * (‖ℓ‖ * (B₂ * ‖v‖))
  · gcongr
  refine le_of_eq_of_le (b := ‖ℓ‖ * ‖v‖ * t * (‖F x‖ * S) + ‖ℓ‖ * ‖v‖ * t * B₂) ?_ ?_
  · ring
  refine le_of_le_of_eq (b := ‖ℓ‖ * ‖v‖ * t * (C * B₁) + ‖ℓ‖ * ‖v‖ * t * B₂) ?_ ?_
  · gcongr
  ring

/-- A uniform gradient bound for a family `F i` dominated by `g`, with gradients bounded by the
singular weight. -/
theorem bpzWardG_exists_fderiv_bound {z : ℂ} (hz0 : z ≠ 0) (hz1 : z ≠ 1) (ℓ : ℂ →L[ℝ] ℝ) (v : ℂ)
    {ι : Type*} (F : ι → ℂ → ℂ) {A₁ : ℝ} (hA₁ : 0 ≤ A₁)
    (hdiff : ∀ i, ∀ x ∈ bpzRegular z, DifferentiableAt ℝ (F i) x)
    (hdom : ∀ i x, ‖F i x‖ ≤ ‖bpzG z x‖)
    (hgrad : ∀ i, ∀ x ∈ bpzRegular z,
      ‖fderiv ℝ (F i) x‖ ≤ A₁ * (1 + ‖x - z‖ ^ (-2 : ℝ))) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ i, ∀ x ∈ bpzRegular z,
      |fderiv ℝ (fun y => ℓ (F i y) * bpzTildeWeight γ χ α₁ α₂ z y) x v| ≤
        A * (1 + ‖x - z‖ ^ (-2 : ℝ)) * bpzTildeWeight γ χ α₁ α₂ z x := by
  obtain ⟨A₂, hA₂0, hA₂⟩ := norm_bpzG_div_le hz0 hz1
  refine ⟨‖ℓ‖ * ‖v‖ * ((|γ * χ| + |γ * α₁| + |γ * α₂|) * A₂ + A₁), by positivity, ?_⟩
  intro i x hx
  have hd := hdom i x
  have hb := bpzWardG_abs_fderiv_le (γ := γ) (χ := χ) (α₁ := α₁) (α₂ := α₂) hx ℓ v
    (hdiff i x hx)
    (le_trans (by gcongr) (hA₂ x hx.2.2 hx.1 hx.2.1)) (hgrad i x hx)
  bound

/-- The truncations `ℓ (g χₙ)` satisfy the gradient bound uniformly in `n`. -/
theorem bpzWardG_fderiv_bound_trunc {z : ℂ} (hz0 : z ≠ 0) (hz1 : z ≠ 1) (ℓ : ℂ →L[ℝ] ℝ) (v : ℂ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ n : ℕ, ∀ x ∈ bpzRegular z,
      |fderiv ℝ (fun x => ℓ (bpzG z x * bpzCutoffSeq z n x) *
          bpzTildeWeight γ χ α₁ α₂ z x) x v| ≤
        A * (1 + ‖x - z‖ ^ (-2 : ℝ)) * bpzTildeWeight γ χ α₁ α₂ z x := by
  /- Uniform gradient bound, singular only at `z`. -/
  have norm_fderiv_bpzG_mul_cutoff_le :
      ∃ A : ℝ, 0 ≤ A ∧ ∀ (n : ℕ) (ξ : ℂ), ξ ≠ z →
        ‖fderiv ℝ (fun x => bpzG z x * bpzCutoffSeq z n x) ξ‖ ≤
          A * (1 + ‖ξ - z‖ ^ (-2 : ℝ)) := by
    obtain ⟨A, hA0, hA⟩ := bpz_exists_norm_fderiv_bpzG_mul_bpzCut_le z
    exact ⟨A, hA0, fun n => hA _ (Nat.cast_add_one_pos n)⟩
  obtain ⟨A₁, hA₁0, hA₁⟩ := norm_fderiv_bpzG_mul_cutoff_le
  exact bpzWardG_exists_fderiv_bound hz0 hz1 ℓ v
    _ hA₁0
    (fun n x _ => ((contDiff_bpzG_mul_cutoff z n).differentiable (by simp)) x)
    (fun n x => by
      /- The cutoffs are nonnegative. -/
      have bpzCutoffSeq_nonneg : 0 ≤ bpzCutoffSeq z n x := bpzCut_nonneg _ z x
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (bpzCutoffSeq_nonneg)]
      exact mul_le_of_le_one_right (norm_nonneg _) (bpzCut_le_one _ z x))
    (fun n x hx => hA₁ n x hx.2.2)

/-- Gradient bound for the Ward test function `ℓ ∘ g` against `k̃`. -/
theorem bpz_g_fderiv_bound {z : ℂ} (hz0 : z ≠ 0) (hz1 : z ≠ 1) (ℓ : ℂ →L[ℝ] ℝ) (v : ℂ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ x ∈ bpzRegular z,
      |fderiv ℝ (fun x => ℓ (bpzG z x) * bpzTildeWeight γ χ α₁ α₂ z x) x v| ≤
        A * (1 + ‖x - z‖ ^ (-2 : ℝ)) * bpzTildeWeight γ χ α₁ α₂ z x := by
  obtain ⟨A, hA0, hA⟩ := bpzWardG_fderiv_bound_trunc (γ := γ) (χ := χ) (α₁ := α₁) (α₂ := α₂)
    hz0 hz1 ℓ v
  refine ⟨A, hA0, fun x hx => ?_⟩
  obtain ⟨n, hn⟩ := (bpzWardG_eventually_eq z ℓ hx).exists
  have hev : (fun y => ℓ (bpzG z y * bpzCutoffSeq z n y) *
      bpzTildeWeight γ χ α₁ α₂ z y) =ᶠ[𝓝 x] fun y => ℓ (bpzG z y) *
        bpzTildeWeight γ χ α₁ α₂ z y := by
    filter_upwards [hn] with y hy
    rw [hy]
  rw [← hev.fderiv_eq]
  exact hA n x hx

/-! ### The kernel bound -/

/-- A Lipschitz-type bound `‖a − b‖ ≤ B ‖x − y‖` gives a bound for the kernel pairing. -/
theorem bpzWardG_abs_sub_mul_kern_le (ℓ : ℂ →L[ℝ] ℝ) (v : ℂ) {a b x y : ℂ} {B : ℝ}
    (hB : 0 ≤ B) (h : ‖a - b‖ ≤ B * ‖x - y‖) :
    |(ℓ a - ℓ b) * bpzKern v (x - y)| ≤ ‖ℓ‖ * ‖v‖ * B := by
  rcases eq_or_ne x y with rfl | hxy
  · rw [sub_self, bpzKern_zero, mul_zero, abs_zero]
    positivity
  · have hd := norm_pos_iff.2 (sub_ne_zero.2 hxy)
    have h1 : |ℓ a - ℓ b| ≤ ‖ℓ‖ * (B * ‖x - y‖) := by
      rw [← map_sub]
      refine le_trans (ℓ.le_opNorm _) ?_
      gcongr
    rw [abs_mul]
    refine le_of_le_of_eq (mul_le_mul h1 (abs_bpzKern_le v (x - y)) (abs_nonneg _) (by positivity)) ?_
    field_simp

/-- The truncations `ℓ (g χₙ)` satisfy the kernel bound uniformly in `n`. -/
theorem bpzWardG_kern_bound_trunc {z : ℂ} (hz0 : z ≠ 0) (hz1 : z ≠ 1) (ℓ : ℂ →L[ℝ] ℝ) (v : ℂ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ n : ℕ, ∀ x ∈ bpzRegular z, ∀ y ∈ bpzRegular z,
      |(ℓ (bpzG z x * bpzCutoffSeq z n x) - ℓ (bpzG z y * bpzCutoffSeq z n y)) *
          bpzKern v (x - y)| ≤
        A * (1 + ‖x - z‖ ^ (-2 : ℝ) + ‖y - z‖ ^ (-2 : ℝ)) := by
  obtain ⟨A, hA0, hA⟩ := norm_bpzG_mul_cutoff_sub_le hz0 hz1
  refine ⟨‖ℓ‖ * ‖v‖ * A, by positivity, fun n x hx y hy => ?_⟩
  have hs : 0 ≤ ‖x - z‖ ^ (-2 : ℝ) := bpz_rpow_neg_two_nonneg (norm_nonneg _)
  have ht : 0 ≤ ‖y - z‖ ^ (-2 : ℝ) := bpz_rpow_neg_two_nonneg (norm_nonneg _)
  have h := bpzWardG_abs_sub_mul_kern_le ℓ v
   
    (by positivity) (hA n x y hx.2.2 hy.2.2)
  bound

/-- Kernel bound for the Ward test function `ℓ ∘ g`. -/
theorem bpz_g_kern_bound {z : ℂ} (hz0 : z ≠ 0) (hz1 : z ≠ 1) (ℓ : ℂ →L[ℝ] ℝ) (v : ℂ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ x ∈ bpzRegular z, ∀ y ∈ bpzRegular z,
      |(ℓ (bpzG z x) - ℓ (bpzG z y)) * bpzKern v (x - y)| ≤
        A * (1 + ‖x - z‖ ^ (-2 : ℝ) + ‖y - z‖ ^ (-2 : ℝ)) := by
  obtain ⟨A, hA0, hA⟩ := bpzWardG_kern_bound_trunc hz0 hz1 ℓ v
  refine ⟨A, hA0, fun x hx y hy => ?_⟩
  obtain ⟨n, hnx, hny⟩ := ((bpzWardG_eventually_eq z ℓ hx).and
    (bpzWardG_eventually_eq z ℓ hy)).exists
  have h := hA n x hx y hy
  rwa [hnx.eq_of_nhds, hny.eq_of_nhds] at h

/-! ### The Ward identity for `ℓ ∘ g` -/

end DOZZ.Proofs

end

section

/-! # The moments entering the BPZ equation

With `k = bpzSoftWeight γ χ α₁ α₂ α₃ 0 z` the degenerate four-point weight and `I = ∫ k dM` the
four-point mass, we name the expectations

* `J = E[I^{-s}]`,
* `E₁ = E[I^{-s-1} ∫ k(x)/(z - x) dM(x)]`,
* `D₁ = E[I^{-s-1} ∫ k(x)/(z - x)² dM(x)]`,
* `D₂ = E[I^{-s-2} (∫ k(x)/(z - x) dM(x))²]`,

and the two sides of the real Ward identity for the test function `ℓ ∘ g`,
`g(x) = x (x - 1)/(z - x)`, in the direction `v`. -/

open MeasureTheory

namespace DOZZ.Proofs

variable {Ω : Type*} [MeasurableSpace Ω] {γ χ α₁ α₂ α₃ : ℝ}

/-- The left side of the real Ward identity for `ℓ ∘ g` in the direction `v`. -/
def bpzWardLHS (P : Measure Ω) (M : Ω → Measure ℂ) (γ χ α₁ α₂ α₃ s : ℝ) (z : ℂ)
    (ℓ : ℂ →L[ℝ] ℝ) (v : ℂ) : ℝ :=
  ∫ ω, (∫ x, bpzSoftWeight γ χ α₁ α₂ α₃ 0 z x ∂M ω) ^ (-(s + 1)) *
    ∫ x, fderiv ℝ (fun x => ℓ (bpzG z x) * bpzTildeWeight γ χ α₁ α₂ z x) x v *
      normPlus x ^ (γ * (α₁ + α₂ + α₃ - χ)) ∂M ω ∂P

/-- The right side of the real Ward identity for `ℓ ∘ g` in the direction `v`. -/
def bpzWardRHS (P : Measure Ω) (M : Ω → Measure ℂ) (γ χ α₁ α₂ α₃ s : ℝ) (z : ℂ)
    (ℓ : ℂ →L[ℝ] ℝ) (v : ℂ) : ℝ :=
  ∫ ω, (s + 1) * ((∫ x, bpzSoftWeight γ χ α₁ α₂ α₃ 0 z x ∂M ω) ^ (-(s + 1) - 1) *
    (γ ^ 2 * ∫ x, ∫ y, (ℓ (bpzG z x) - ℓ (bpzG z y)) * (bpzSoftWeight γ χ α₁ α₂ α₃ 0 z x *
      bpzSoftWeight γ χ α₁ α₂ α₃ 0 z y) * bpzKern v (x - y) / 2 ∂M ω ∂M ω)) ∂P

/-- The real Ward identity for `ℓ ∘ g`. -/
theorem bpzWardLHS_eq_wardRHS (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (hγ : 0 < γ) (hγ2 : γ < 2) (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M) (hMm : Measurable M)
    (hχ : 0 < χ) (hα₁ : α₁ < Q γ) (hα₂ : α₂ < Q γ) (hα₃ : α₃ < Q γ)
    (hs : 0 ≤ fourPointSExp γ (-χ) α₁ α₂ α₃) {z : ℂ} (hz0 : z ≠ 0) (hz1 : z ≠ 1)
    (ℓ : ℂ →L[ℝ] ℝ) (v : ℂ) :
    bpzWardLHS P M γ χ α₁ α₂ α₃ (fourPointSExp γ (-χ) α₁ α₂ α₃) z ℓ v =
      bpzWardRHS P M γ χ α₁ α₂ α₃ (fourPointSExp γ (-χ) α₁ α₂ α₃) z ℓ v :=
  by
  /- The Ward identity for the test function `ℓ ∘ g`, `g(x) = x(x-1)/(z-x)`. -/
  obtain ⟨A₁, hA₁0, hA₁⟩ := bpzWardG_fderiv_bound_trunc (γ := γ) (χ := χ) (α₁ := α₁)
    (α₂ := α₂) hz0 hz1 ℓ v
  obtain ⟨A₂, hA₂0, hA₂⟩ := bpzWardG_kern_bound_trunc hz0 hz1 ℓ v
  refine bpz_fourPoint_ward_extend P X hX hγ hγ2 M hM hMm hχ hα₁ hα₂ hα₃ hs hz0 hz1
    (φ := fun x => ℓ (bpzG z x)) (φn := fun n x => ℓ (bpzG z x * bpzCutoffSeq z n x))
    (bpzWardG_contDiff z · ℓ) (bpzWardG_hasCompactSupport z · ℓ)
    (bpzWardG_tsupport_subset z · ℓ) (bpzWardG_measurable z ℓ)
    (fun x hx => bpzWardG_eventually_eq z ℓ hx) v (A := A₁ + A₂) ?_ ?_
  · intro n x hx
    refine (hA₁ n x hx).trans ?_
    have h1 : 0 ≤ 1 + ‖x - z‖ ^ (-2 : ℝ) := by positivity
    have h2 := bpzTildeWeight_nonneg (γ := γ) (χ := χ) (α₁ := α₁) (α₂ := α₂) z x
    bound
  · intro n x hx y hy
    refine (hA₂ n x hx y hy).trans ?_
    bound

/-- `J = E[I^{-s}]`. -/
def bpzMomJ (P : Measure Ω) (M : Ω → Measure ℂ) (γ χ α₁ α₂ α₃ s : ℝ) (z : ℂ) :
    ℝ :=
  ∫ ω, (∫ x, bpzSoftWeight γ χ α₁ α₂ α₃ 0 z x ∂M ω) ^ (-s) ∂P

/-- `E₁ = E[I^{-s-1} ∫ k(x)/(z - x) dM(x)]`. -/
def bpzMomE1 (P : Measure Ω) (M : Ω → Measure ℂ) (γ χ α₁ α₂ α₃ s : ℝ) (z : ℂ) :
    ℂ :=
  ∫ ω, (((∫ x, bpzSoftWeight γ χ α₁ α₂ α₃ 0 z x ∂M ω) ^ (-s - 1) : ℝ) : ℂ) *
    ∫ x, ((bpzSoftWeight γ χ α₁ α₂ α₃ 0 z x : ℝ) : ℂ) / (z - x) ∂M ω ∂P

/-- `D₁ = E[I^{-s-1} ∫ k(x)/(z - x)² dM(x)]`. -/
def bpzMomD1 (P : Measure Ω) (M : Ω → Measure ℂ) (γ χ α₁ α₂ α₃ s : ℝ) (z : ℂ) :
    ℂ :=
  ∫ ω, (((∫ x, bpzSoftWeight γ χ α₁ α₂ α₃ 0 z x ∂M ω) ^ (-s - 1) : ℝ) : ℂ) *
    ∫ x, ((bpzSoftWeight γ χ α₁ α₂ α₃ 0 z x : ℝ) : ℂ) / (z - x) ^ 2 ∂M ω ∂P

/-- `D₂ = E[I^{-s-2} (∫ k(x)/(z - x) dM(x))²]`. -/
def bpzMomD2 (P : Measure Ω) (M : Ω → Measure ℂ) (γ χ α₁ α₂ α₃ s : ℝ) (z : ℂ) :
    ℂ :=
  ∫ ω, (((∫ x, bpzSoftWeight γ χ α₁ α₂ α₃ 0 z x ∂M ω) ^ (-s - 2) : ℝ) : ℂ) *
    (∫ x, ((bpzSoftWeight γ χ α₁ α₂ α₃ 0 z x : ℝ) : ℂ) / (z - x) ∂M ω) ^ 2 ∂P

end DOZZ.Proofs

end

section

/-! # The right side of the Ward identity for the four-point combination

For the test function `ℓ ∘ g`, `g(x) = x (x - 1)/(z - x)`, the real Ward integrand is
`H(x, y) = (ℓ g(x) - ℓ g(y)) k(x) k(y) K_v(x - y) / 2`.  The four directions `(Re, 1)`,
`(Im, 1)`, `(Re, i)`, `(Im, i)` combine pointwise into
`k(x) k(y) (1 - z (z - 1) / ((z - x) (z - y))) / 4`, off the diagonal.  Since the chaos measure
has no atoms, the combination of the four double integrals is
`(I² - z (z - 1) D²) / 4` with `I = ∫ k dM` and `D = ∫ k/(z - x) dM`, and taking expectations
yields the combination of the moments `J` and `D₂`. -/

open MeasureTheory _root_.ProbabilityTheory Filter Topology
open scoped _root_.ENNReal _root_.NNReal

namespace DOZZ.Proofs

variable {γ χ α₁ α₂ α₃ : ℝ}

/-- The real Ward integrand `(ℓ g(x) - ℓ g(y)) k(x) k(y) K_v(x - y) / 2`. -/
def bpzWCR_H (z : ℂ) (k : ℂ → ℝ) (ℓ : ℂ →L[ℝ] ℝ) (v x y : ℂ) : ℝ :=
  (ℓ (bpzG z x) - ℓ (bpzG z y)) * (k x * k y) * bpzKern v (x - y) / 2

/-! ### Elementary inequalities -/

/-- The elementary inequality `1/u ≤ 1 + 1/u²`. -/
theorem bpzWCR_inv_le (u : ℝ) : u⁻¹ ≤ 1 + (u ^ 2)⁻¹ := by
  rw [← inv_pow]
  linarith [sq_nonneg (u⁻¹ - 1 / 2)]

/-- The algebra behind the domination of the Ward integrand by `A/2 (g(x) k(y) + k(x) g(y))`. -/
theorem bpzWCR_alg_bound {A r s a b : ℝ} (hA : 0 ≤ A) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    A * (1 + r + s) * (a * b) / 2 ≤ A / 2 * ((1 + r) * a * b + a * ((1 + s) * b)) := by
  have h := mul_nonneg hA (mul_nonneg ha hb)
  linarith

/-! ### The pointwise combination -/

/-- The four real products `a_j w / 2` combine through the four real coefficients `a_j`. -/
theorem bpzWCR_alg (a₁ a₂ a₃ a₄ w : ℝ) :
    (((a₁ * w / 2 : ℝ) : ℂ) + Complex.I * ((a₂ * w / 2 : ℝ) : ℂ) -
        Complex.I * ((a₃ * w / 2 : ℝ) : ℂ) + ((a₄ * w / 2 : ℝ) : ℂ)) / 2 =
      (w / 2) *
        ((a₁ + Complex.I * a₂ - Complex.I * a₃ + a₄) / 2) := by
  push_cast
  ring

/-- The Ward integrand with the kernel pairing factored out. -/
theorem bpzWCR_H_eq (z : ℂ) (k : ℂ → ℝ) (ℓ : ℂ →L[ℝ] ℝ) (v x y : ℂ) :
    bpzWCR_H z k ℓ v x y =
      (ℓ (bpzG z x) - ℓ (bpzG z y)) * bpzKern v (x - y) * (k x * k y) / 2 := by
  unfold bpzWCR_H
  ring

/-- Off the diagonal, the four real Ward integrands combine into
`(k(x) k(y) - z (z - 1) (k(x)/(z - x)) (k(y)/(z - y))) / 4`. -/
theorem bpzWCR_pointwise {z x y : ℂ} (k : ℂ → ℝ) (hxy : x ≠ y) (hx : x ≠ z) (hy : y ≠ z) :
    (bpzWCR_H z k Complex.reCLM 1 x y +
        Complex.I * bpzWCR_H z k Complex.imCLM 1 x y -
        Complex.I * bpzWCR_H z k Complex.reCLM Complex.I x y +
        bpzWCR_H z k Complex.imCLM Complex.I x y) / 2 =
      (k x * k y - z * (z - 1) * ((k x / (z - x)) * (k y / (z - y)))) /
        4 := by
  /- The real kernels of `Re g`, `Im g` combine into the difference quotient of `g`. -/
  have h2 : (bpzG z x - bpzG z y) / (x - y) =
      -1 + z * (z - 1) / ((z - x) * (z - y)) := bpz_g_diff_quot hxy hx hy
  have hxy' : x - y ≠ 0 := sub_ne_zero.mpr hxy
  have hzx : z - x ≠ 0 := sub_ne_zero.mpr hx.symm
  have hzy : z - y ≠ 0 := sub_ne_zero.mpr hy.symm
  simp only [bpzWCR_H_eq, bpzWCR_alg, Complex.reCLM_apply, Complex.imCLM_apply]
  conv_lhs => rhs; equals -(bpzG z x - bpzG z y) / (2 * (x - y)) =>
    rw [← Complex.sub_re, ← Complex.sub_im, bpz_wirt_kern_alg,
      bpz_kern_wirtinger (sub_ne_zero.mpr hxy)]
    ring
  conv_lhs => rhs; equals -((bpzG z x - bpzG z y) / (x - y)) / 2 => field_simp
  rw [h2]
  push_cast
  field_simp
  ring

/-! ### Measurability and integrability on the product -/

/-- The Ward integrand is jointly measurable. -/
theorem bpzWCR_H_measurable (z : ℂ) {k : ℂ → ℝ} (hk : Measurable k) (ℓ : ℂ →L[ℝ] ℝ) (v : ℂ) :
    Measurable (Function.uncurry (bpzWCR_H z k ℓ v)) := by
  have hg := bpzWardG_measurable z ℓ
  exact ((((hg.comp measurable_fst).sub (hg.comp measurable_snd)).mul
    ((hk.comp measurable_fst).mul (hk.comp measurable_snd))).mul
      ((measurable_bpzKern v).comp (measurable_fst.sub measurable_snd))).div_const _

/-- The weight `k` is integrable once the singular weight `(1 + ‖x - z‖^{-2}) k` is. -/
theorem bpzWCR_integrable_k {z : ℂ} {m : Measure ℂ} {k : ℂ → ℝ} (hkm : Measurable k)
    (hk0 : ∀ x, 0 ≤ k x) (hgi : Integrable (fun x => (1 + ‖x - z‖ ^ (-2 : ℝ)) * k x) m) :
    Integrable k m := by
  refine hgi.mono' hkm.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (hk0 x)]
  have h : 0 ≤ ‖x - z‖ ^ (-2 : ℝ) := bpz_rpow_neg_two_nonneg (norm_nonneg _)
  exact le_mul_of_one_le_left (hk0 x) (by linarith)

/-- An almost sure property of the points of `m` holds for both coordinates `m ⊗ m`-a.e. -/
theorem bpzWCR_ae_prod {m : Measure ℂ} [IsFiniteMeasure m] {s : Set ℂ} (h : ∀ᵐ x ∂m, x ∈ s) :
    ∀ᵐ p ∂m.prod m, p.1 ∈ s ∧ p.2 ∈ s := by
  filter_upwards [((Measure.quasiMeasurePreserving_fst (μ := m) (ν := m)).ae h), ((Measure.quasiMeasurePreserving_snd (μ := m) (ν := m)).ae h)] with p hp1 hp2
  exact ⟨hp1, hp2⟩

/-- Integrability of the Ward integrand on the product and the bound for its double integral. -/
theorem bpzWCR_integrable_double {z : ℂ} {m : Measure ℂ} [IsFiniteMeasure m] {k : ℂ → ℝ}
    (hkm : Measurable k) (hk0 : ∀ x, 0 ≤ k x) (hreg : ∀ᵐ x ∂m, x ∈ bpzRegular z)
    (hgi : Integrable (fun x => (1 + ‖x - z‖ ^ (-2 : ℝ)) * k x) m)
    (ℓ : ℂ →L[ℝ] ℝ) (v : ℂ) {A : ℝ} (hA0 : 0 ≤ A)
    (hA : ∀ x ∈ bpzRegular z, ∀ y ∈ bpzRegular z,
      |(ℓ (bpzG z x) - ℓ (bpzG z y)) * bpzKern v (x - y)| ≤
        A * (1 + ‖x - z‖ ^ (-2 : ℝ) + ‖y - z‖ ^ (-2 : ℝ))) :
    Integrable (fun p => bpzWCR_H z k ℓ v p.1 p.2) (m.prod m) ∧
      |∫ x, ∫ y, bpzWCR_H z k ℓ v x y ∂m ∂m| ≤
        A * ((∫ x, (1 + ‖x - z‖ ^ (-2 : ℝ)) * k x ∂m) * ∫ x, k x ∂m) := by
  have hki : Integrable k m := bpzWCR_integrable_k hkm hk0 hgi
  have hbi : Integrable (fun p => A / 2 * ((1 + ‖p.1 - z‖ ^ (-2 : ℝ)) * k p.1 * k p.2 +
      k p.1 * ((1 + ‖p.2 - z‖ ^ (-2 : ℝ)) * k p.2))) (m.prod m) :=
    ((hgi.mul_prod hki).add (hki.mul_prod hgi)).const_mul _
  have hbd : ∀ᵐ p ∂m.prod m, ‖bpzWCR_H z k ℓ v p.1 p.2‖ ≤
      A / 2 * ((1 + ‖p.1 - z‖ ^ (-2 : ℝ)) * k p.1 * k p.2 +
        k p.1 * ((1 + ‖p.2 - z‖ ^ (-2 : ℝ)) * k p.2)) := by
    filter_upwards [bpzWCR_ae_prod hreg] with p hp
    /- Pointwise domination of the Ward integrand on the regular set. -/
    dsimp [Norm.norm]
    have hkk := mul_nonneg (hk0 (p.1)) (hk0 (p.2))
    rw [bpzWCR_H_eq, abs_div, abs_two, abs_mul, abs_of_nonneg hkk]
    refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (hA (p.1) hp.1 (p.2) hp.2) hkk)
      zero_le_two).trans ?_
    have := bpzWCR_alg_bound (A := A) (r := ‖(p.1) - z‖ ^ (-2 : ℝ)) (s := ‖(p.2) - z‖ ^ (-2 : ℝ))
      hA0 (hk0 (p.1)) (hk0 (p.2))
    linarith
  have hint :=
    hbi.mono' (bpzWCR_H_measurable z hkm ℓ v).aestronglyMeasurable hbd
  refine ⟨hint, ?_⟩
  rw [show ∫ x, ∫ y, bpzWCR_H z k ℓ v x y ∂m ∂m =
    ∫ p : ℂ × ℂ, bpzWCR_H z k ℓ v p.1 p.2 ∂m.prod m from
      (integral_prod _ hint).symm,
    ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le hbi hbd).trans (le_of_eq ?_)
  rw [integral_const_mul, integral_add (hgi.mul_prod hki) (hki.mul_prod hgi),
    integral_prod_mul (f := fun x => (1 + ‖x - z‖ ^ (-2 : ℝ)) * k x) (g := k),
    integral_prod_mul (f := k) (g := fun x => (1 + ‖x - z‖ ^ (-2 : ℝ)) * k x)]
  ring

/-! ### The combination of the four double integrals -/

/-- A combination of four integrable real functions, as a complex integral. -/
theorem bpzWCR_integral_comb {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f₁ f₂ f₃ f₄ : α → ℝ} (h₁ : Integrable f₁ μ) (h₂ : Integrable f₂ μ) (h₃ : Integrable f₃ μ)
    (h₄ : Integrable f₄ μ) :
    (∫ a, f₁ a ∂μ + Complex.I * ∫ a, f₂ a ∂μ -
        Complex.I * ∫ a, f₃ a ∂μ + ∫ a, f₄ a ∂μ) / 2 =
      ∫ a, (f₁ a + Complex.I * f₂ a - Complex.I * f₃ a +
        f₄ a) / 2 ∂μ := by
  have i₁ : Integrable (fun a => (f₁ a : ℂ)) μ := h₁.ofReal
  have i₂ : Integrable (fun a => Complex.I * f₂ a) μ := h₂.ofReal.const_mul _
  have i₃ : Integrable (fun a => Complex.I * f₃ a) μ := h₃.ofReal.const_mul _
  have i₄ : Integrable (fun a => (f₄ a : ℂ)) μ := h₄.ofReal
  have i₁₂ : Integrable (fun a => f₁ a + Complex.I * f₂ a) μ := i₁.add i₂
  have i₁₂₃ : Integrable (fun a => f₁ a + Complex.I * f₂ a -
      Complex.I * f₃ a) μ := i₁₂.sub i₃
  rw [integral_div, integral_add i₁₂₃ i₄, integral_sub i₁₂ i₃, integral_add i₁ i₂,
    integral_const_mul, integral_const_mul, integral_complex_ofReal, integral_complex_ofReal,
    integral_complex_ofReal, integral_complex_ofReal]

/-- The combination of four integrable real functions is integrable. -/
theorem bpzWCR_integrable_comb {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f₁ f₂ f₃ f₄ : α → ℝ} (h₁ : Integrable f₁ μ) (h₂ : Integrable f₂ μ) (h₃ : Integrable f₃ μ)
    (h₄ : Integrable f₄ μ) :
    Integrable (fun a => (f₁ a + Complex.I * f₂ a -
      Complex.I * f₃ a + f₄ a) / 2) μ := by
  have i₁ : Integrable (fun a => (f₁ a : ℂ)) μ := h₁.ofReal
  have i₂ : Integrable (fun a => Complex.I * f₂ a) μ := h₂.ofReal.const_mul _
  have i₃ : Integrable (fun a => Complex.I * f₃ a) μ := h₃.ofReal.const_mul _
  have i₄ : Integrable (fun a => (f₄ a : ℂ)) μ := h₄.ofReal
  have i₁₂ := i₁.add i₂
  fun_prop

/-- The combination of the four real Ward integrals, for a measure without atoms. -/
theorem bpzWCR_combo {z : ℂ} {m : Measure ℂ} [IsFiniteMeasure m] (hno : ∀ x, m {x} = 0)
    (hreg : ∀ᵐ x ∂m, x ∈ bpzRegular z) {k : ℂ → ℝ} (hki : Integrable k m)
    (hdi : Integrable (fun x => k x / (z - x)) m)
    (h₁ : Integrable (fun p => bpzWCR_H z k Complex.reCLM 1 p.1 p.2) (m.prod m))
    (h₂ : Integrable (fun p => bpzWCR_H z k Complex.imCLM 1 p.1 p.2) (m.prod m))
    (h₃ : Integrable (fun p => bpzWCR_H z k Complex.reCLM Complex.I p.1 p.2)
      (m.prod m))
    (h₄ : Integrable (fun p => bpzWCR_H z k Complex.imCLM Complex.I p.1 p.2)
      (m.prod m)) :
    (∫ x, ∫ y, bpzWCR_H z k Complex.reCLM 1 x y ∂m ∂m +
        Complex.I * ∫ x, ∫ y, bpzWCR_H z k Complex.imCLM 1 x y ∂m ∂m -
        Complex.I * ∫ x, ∫ y, bpzWCR_H z k Complex.reCLM Complex.I x y ∂m ∂m +
        ((∫ x, ∫ y, bpzWCR_H z k Complex.imCLM Complex.I x y ∂m ∂m : ℝ) : ℂ)) / 2 =
      ((∫ x, k x ∂m) ^ 2 - z * (z - 1) * (∫ x, k x / (z - x) ∂m) ^ 2) / 4 := by
  have e : ∀ (ℓ : ℂ →L[ℝ] ℝ) (v : ℂ),
      Integrable (fun p => bpzWCR_H z k ℓ v p.1 p.2) (m.prod m) →
      ∫ x, ∫ y, bpzWCR_H z k ℓ v x y ∂m ∂m =
        ∫ p : ℂ × ℂ, bpzWCR_H z k ℓ v p.1 p.2 ∂m.prod m := fun ℓ v h =>
    (integral_prod (fun p : ℂ × ℂ => bpzWCR_H z k ℓ v p.1 p.2) h).symm
  rw [e _ _ h₁, e _ _ h₂, e _ _ h₃, e _ _ h₄, bpzWCR_integral_comb h₁ h₂ h₃ h₄]
  have hae : ∀ᵐ p ∂m.prod m, (bpzWCR_H z k Complex.reCLM 1 p.1 p.2 +
        Complex.I * bpzWCR_H z k Complex.imCLM 1 p.1 p.2 -
        Complex.I * bpzWCR_H z k Complex.reCLM Complex.I p.1 p.2 +
        bpzWCR_H z k Complex.imCLM Complex.I p.1 p.2) / 2 =
      (k p.1 * k p.2 - z * (z - 1) *
        ((k p.1 / (z - p.1)) * (k p.2 / (z - p.2)))) / 4 := by
    /- For a measure without atoms the diagonal is null for the product measure. -/
    have bpzWCR_ae_prod_ne : ∀ᵐ p ∂m.prod m, p.1 ≠ p.2 := by
      have hm : MeasurableSet {p : ℂ × ℂ | p.1 ≠ p.2} :=
        (measurableSet_eq_fun measurable_fst measurable_snd).compl
      rw [Measure.ae_prod_iff_ae_ae hm]
      refine Eventually.of_forall fun x => ?_
      rw [ae_iff]
      have : {y : ℂ | ¬ ((x, y).1 ≠ (x, y).2)} = {x} := by
        ext y
        simp [eq_comm]
      simpa using hno x
    filter_upwards [bpzWCR_ae_prod hreg, bpzWCR_ae_prod_ne] with p hp hne
    exact bpzWCR_pointwise k hne hp.1.2.2 hp.2.2.2
  have j₁ : Integrable (fun p => (k p.1 : ℂ) * k p.2) (m.prod m) :=
    hki.ofReal.mul_prod hki.ofReal
  rw [integral_congr_ae hae, integral_div, integral_sub j₁ ((hdi.mul_prod hdi).const_mul _), integral_const_mul,
    integral_prod_mul (f := fun x => (k x : ℂ)) (g := fun x => (k x : ℂ)),
    integral_prod_mul (f := fun x => (k x : ℂ) / (z - x)) (g := fun x => (k x : ℂ) / (z - x)),
    integral_complex_ofReal]
  ring

/-! ### The expectation over the randomness -/

/-- The integrand of the right side of the Ward identity, as a function of the measure. -/
def bpzWCR_F (k : ℂ → ℝ) (γ s : ℝ) (z : ℂ) (ℓ : ℂ →L[ℝ] ℝ) (v : ℂ)
    (m : Measure ℂ) : ℝ :=
  (s + 1) * ((∫ x, k x ∂m) ^ (-(s + 1) - 1) * (γ ^ 2 * ∫ x, ∫ y, bpzWCR_H z k ℓ v x y ∂m ∂m))

/-- The standing hypotheses of the Ward combination, for a weight `k` and a random measure `M`. -/
structure bpzWCR_Data {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (M : Ω → Measure ℂ)
    (k : ℂ → ℝ) (z : ℂ) (s : ℝ) : Prop where
  meas : Measurable M
  fin : ∀ ω, IsFiniteMeasure (M ω)
  km : Measurable k
  nonneg : ∀ x, 0 ≤ k x
  s_nonneg : 0 ≤ s
  noAtoms : ∀ᵐ ω ∂P, ∀ x, M ω {x} = 0
  regular : ∀ᵐ ω ∂P, ∀ᵐ x ∂M ω, x ∈ bpzRegular z
  sing : ∀ᵐ ω ∂P, Integrable (fun x => (1 + ‖x - z‖ ^ (-2 : ℝ)) * k x) (M ω)
  pos : ∀ᵐ ω ∂P, 0 < ∫ x, k x ∂M ω
  dom : Integrable (fun ω => (∫ x, k x ∂M ω) ^ (-(s + 1)) *
    ∫ x, (1 + ‖x - z‖ ^ (-2 : ℝ)) * k x ∂M ω) P

/-- The algebra behind the domination of the Ward integrand in `ω`. -/
theorem bpzWCR_dom_alg {a b I G T A c γ : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) (hab : b = a * I)
    (hT : |T| ≤ A * (G * I)) :
    |c * (a * (γ ^ 2 * T))| ≤ c * γ ^ 2 * A * (b * G) := by
  rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hc, abs_of_nonneg ha, abs_of_nonneg (sq_nonneg γ)]
  refine le_of_le_of_eq (b := c * (a * (γ ^ 2 * (A * (G * I))))) ?_ ?_
  · gcongr
  rw [hab]; ring

/-- The integrand of the right side of the Ward identity is integrable, dominated by
`I^{-(s+1)} ∫ (1 + ‖x - z‖^{-2}) k dM`. -/
theorem bpzWCR_F_integrable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {M : Ω → Measure ℂ}
    {k : ℂ → ℝ} {z : ℂ} {s : ℝ} (D : bpzWCR_Data P M k z s) (γ : ℝ) (ℓ : ℂ →L[ℝ] ℝ) (v : ℂ)
    {A : ℝ} (hA0 : 0 ≤ A)
    (hA : ∀ x ∈ bpzRegular z, ∀ y ∈ bpzRegular z,
      |(ℓ (bpzG z x) - ℓ (bpzG z y)) * bpzKern v (x - y)| ≤
        A * (1 + ‖x - z‖ ^ (-2 : ℝ) + ‖y - z‖ ^ (-2 : ℝ))) :
    Integrable (fun ω => bpzWCR_F k γ s z ℓ v (M ω)) P := by
  /- The integrand of the right side of the Ward identity is measurable in `ω`. -/
  have bpzWCR_F_measurable : Measurable (fun ω => bpzWCR_F k γ s z ℓ v (M ω)) := measurable_const.mul ((((measurable_integral_measure D.km).comp D.meas).pow_const _).mul
    (measurable_const.mul
      (bpz_measurable_double_integral D.meas D.fin D.meas D.fin _ (bpzWCR_H_measurable z D.km ℓ v))))
  refine (D.dom.const_mul ((s + 1) * γ ^ 2 * A)).mono'
    (bpzWCR_F_measurable).aestronglyMeasurable ?_
  filter_upwards [D.regular, D.sing, D.pos] with ω hr hg hp
  have := D.fin ω
  exact bpzWCR_dom_alg (Real.rpow_nonneg hp.le _) (by linarith [D.s_nonneg]) (by
      rw [← Real.rpow_add_one hp.ne']
      ring_nf)
    (bpzWCR_integrable_double D.km D.nonneg hr hg ℓ v hA0 hA).2

/-! ### The expectation of the combination -/

/-- The weight `k/(z - x)` is integrable once the singular weight is. -/
theorem bpzWCR_integrable_div {z : ℂ} {m : Measure ℂ} {k : ℂ → ℝ} (hkm : Measurable k)
    (hk0 : ∀ x, 0 ≤ k x) (hreg : ∀ᵐ x ∂m, x ∈ bpzRegular z)
    (hgi : Integrable (fun x => (1 + ‖x - z‖ ^ (-2 : ℝ)) * k x) m) :
    Integrable (fun x => k x / (z - x)) m := by
  refine hgi.mono' ((Complex.measurable_ofReal.comp hkm).div
    (measurable_const.sub measurable_id)).aestronglyMeasurable ?_
  filter_upwards [hreg] with x hx
  /- `‖t/(z - x)‖ ≤ (1 + ‖x - z‖^{-2}) t` for `t ≥ 0`. -/
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (hk0 x), norm_sub_rev,
    Real.rpow_neg (norm_pos_iff.mpr (sub_ne_zero.mpr hx.2.2)).le, Real.rpow_two]
  refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_right (bpzWCR_inv_le _) (hk0 x))
  ring

/-- The mass is bounded by the singular mass. -/
theorem bpzWCR_integral_le {z : ℂ} {m : Measure ℂ} {k : ℂ → ℝ} (hkm : Measurable k)
    (hk0 : ∀ x, 0 ≤ k x) (hgi : Integrable (fun x => (1 + ‖x - z‖ ^ (-2 : ℝ)) * k x) m) :
    ∫ x, k x ∂m ≤ ∫ x, (1 + ‖x - z‖ ^ (-2 : ℝ)) * k x ∂m := by
  refine integral_mono (bpzWCR_integrable_k hkm hk0 hgi) hgi fun x => ?_
  have h : 0 ≤ ‖x - z‖ ^ (-2 : ℝ) := bpz_rpow_neg_two_nonneg (norm_nonneg _)
  exact le_mul_of_one_le_left (hk0 x) (by linarith)

/-- The algebra behind the identification of the combination with `J` and `D₂`. -/
theorem bpzWCR_alg2 (c a γ I T₁ T₂ T₃ T₄ : ℝ) (z D : ℂ)
    (h : (T₁ + Complex.I * T₂ - Complex.I * T₃ + T₄) / 2 =
      (I ^ 2 - z * (z - 1) * D ^ 2) / 4) :
    (((c * (a * (γ ^ 2 * T₁)) : ℝ) : ℂ) + Complex.I * ((c * (a * (γ ^ 2 * T₂)) : ℝ) : ℂ) -
        Complex.I * ((c * (a * (γ ^ 2 * T₃)) : ℝ) : ℂ) +
        ((c * (a * (γ ^ 2 * T₄)) : ℝ) : ℂ)) / 2 =
      (c : ℂ) * ((γ ^ 2 / 4 : ℝ) : ℂ) *
        (((a * I ^ 2 : ℝ) : ℂ) - z * (z - 1) * ((a : ℂ) * D ^ 2)) := by
  push_cast at h ⊢
  linear_combination ((c : ℂ) * a * γ ^ 2) * h

/-- `I^{-s} = I^{-s-2} I²`. -/
theorem bpzWCR_rpow_neg_two {I : ℝ} (hI : 0 < I) (s : ℝ) :
    I ^ (-s) = I ^ (-s - 2) * I ^ 2 := by
  rw [← Real.rpow_two, ← Real.rpow_add hI]
  ring_nf

/-- The combination of the four expectations, for abstract data. -/
theorem bpzWCR_main {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {M : Ω → Measure ℂ}
    {k : ℂ → ℝ} {z : ℂ} {s γ : ℝ} (D : bpzWCR_Data P M k z s) (hγ : γ ≠ 0) (hz0 : z ≠ 0)
    (hz1 : z ≠ 1) :
    (∫ ω, bpzWCR_F k γ s z Complex.reCLM 1 (M ω) ∂P +
        Complex.I * ∫ ω, bpzWCR_F k γ s z Complex.imCLM 1 (M ω) ∂P -
        Complex.I * ∫ ω, bpzWCR_F k γ s z Complex.reCLM Complex.I (M ω) ∂P +
        ((∫ ω, bpzWCR_F k γ s z Complex.imCLM Complex.I (M ω) ∂P : ℝ) : ℂ)) / 2 =
      ((s + 1 : ℝ) : ℂ) * ((γ ^ 2 / 4 : ℝ) : ℂ) *
        (((∫ ω, (∫ x, k x ∂M ω) ^ (-s) ∂P : ℝ) : ℂ) -
          z * (z - 1) * ∫ ω, ((∫ x, k x ∂M ω) ^ (-s - 2) : ℝ) *
            (∫ x, k x / (z - x) ∂M ω) ^ 2 ∂P) := by
  /- The integrand of `J = E[I^{-s}]` is integrable. -/
  have bpzWCR_J_integrable : Integrable (fun ω => (∫ x, k x ∂M ω) ^ (-s)) P := by
    refine D.dom.mono' (((measurable_integral_measure D.km).comp D.meas).pow_const _
      ).aestronglyMeasurable ?_
    filter_upwards [D.sing, D.pos] with ω hg hp
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hp.le _)]
    conv_lhs => equals (∫ x, k x ∂M ω) ^ (-(s + 1)) * ∫ x, k x ∂M ω =>
      rw [← Real.rpow_add_one hp.ne']; ring_nf
    exact mul_le_mul_of_nonneg_left (bpzWCR_integral_le D.km D.nonneg hg)
      (Real.rpow_nonneg hp.le _)
  obtain ⟨A₁, hA₁0, hA₁⟩ := bpz_g_kern_bound hz0 hz1 Complex.reCLM 1
  obtain ⟨A₂, hA₂0, hA₂⟩ := bpz_g_kern_bound hz0 hz1 Complex.imCLM 1
  obtain ⟨A₃, hA₃0, hA₃⟩ := bpz_g_kern_bound hz0 hz1 Complex.reCLM Complex.I
  obtain ⟨A₄, hA₄0, hA₄⟩ := bpz_g_kern_bound hz0 hz1 Complex.imCLM Complex.I
  have F₁ := bpzWCR_F_integrable D γ Complex.reCLM 1 hA₁0 hA₁
  have F₂ := bpzWCR_F_integrable D γ Complex.imCLM 1 hA₂0 hA₂
  have F₃ := bpzWCR_F_integrable D γ Complex.reCLM Complex.I hA₃0 hA₃
  have F₄ := bpzWCR_F_integrable D γ Complex.imCLM Complex.I hA₄0 hA₄
  /- The almost sure identity for the combination of the four Ward integrands. -/
  have hae :
      ∀ᵐ ω ∂P, (bpzWCR_F k γ s z Complex.reCLM 1 (M ω) +
          Complex.I * bpzWCR_F k γ s z Complex.imCLM 1 (M ω) -
          Complex.I * bpzWCR_F k γ s z Complex.reCLM Complex.I (M ω) +
          bpzWCR_F k γ s z Complex.imCLM Complex.I (M ω)) / 2 =
        ((s + 1 : ℝ) : ℂ) * ((γ ^ 2 / 4 : ℝ) : ℂ) *
          ((((∫ x, k x ∂M ω) ^ (-s) : ℝ) : ℂ) - z * (z - 1) *
            ((((∫ x, k x ∂M ω) ^ (-s - 2) : ℝ) : ℂ) * (∫ x, (k x : ℂ) / (z - x) ∂M ω) ^ 2)) := by
    obtain ⟨A₁, hA₁0, hA₁⟩ := bpz_g_kern_bound hz0 hz1 Complex.reCLM 1
    obtain ⟨A₂, hA₂0, hA₂⟩ := bpz_g_kern_bound hz0 hz1 Complex.imCLM 1
    obtain ⟨A₃, hA₃0, hA₃⟩ := bpz_g_kern_bound hz0 hz1 Complex.reCLM Complex.I
    obtain ⟨A₄, hA₄0, hA₄⟩ := bpz_g_kern_bound hz0 hz1 Complex.imCLM Complex.I
    filter_upwards [D.noAtoms, D.regular, D.sing, D.pos] with ω hno hr hg hp
    have := D.fin ω
    unfold bpzWCR_F
    rw [show -(s + 1) - 1 = -s - 2 by ring, bpzWCR_rpow_neg_two hp s]
    exact bpzWCR_alg2 _ _ _ _ _ _ _ _ _ _ (bpzWCR_combo hno hr (bpzWCR_integrable_k D.km D.nonneg hg) (bpzWCR_integrable_div D.km D.nonneg hr hg)
      (bpzWCR_integrable_double D.km D.nonneg hr hg Complex.reCLM 1 hA₁0 hA₁).1
      (bpzWCR_integrable_double D.km D.nonneg hr hg Complex.imCLM 1 hA₂0 hA₂).1
      (bpzWCR_integrable_double D.km D.nonneg hr hg Complex.reCLM Complex.I hA₃0 hA₃).1
      (bpzWCR_integrable_double D.km D.nonneg hr hg Complex.imCLM Complex.I hA₄0 hA₄).1)
  have hs1 : ((s + 1 : ℝ) : ℂ) ≠ 0 := by
    have := D.s_nonneg
    exact_mod_cast (by positivity)
  have hγ4 : ((γ ^ 2 / 4 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (by positivity)
  have hc' := mul_ne_zero hs1 hγ4
  have hJc : Integrable (fun ω => (((∫ x, k x ∂M ω) ^ (-s) : ℝ) : ℂ)) P :=
    (bpzWCR_J_integrable).ofReal
  rw [bpzWCR_integral_comb F₁ F₂ F₃ F₄, integral_congr_ae hae, integral_const_mul,
    integral_sub hJc (by
      refine (hJc.sub ((bpzWCR_integrable_comb F₁ F₂ F₃ F₄).div_const ((s + 1 : ℝ) * ((γ ^ 2 / 4 : ℝ) : ℂ)))).congr ?_
      filter_upwards [hae] with ω hω
      simp only [Pi.sub_apply, hω, mul_div_cancel_left₀ _ hc']
      ring), integral_const_mul, integral_complex_ofReal]

/-- **The combination of the four Ward right sides.** For the test function `g(x) = x(x-1)/(z-x)`
the combination `(R_{Re,1} + i R_{Im,1} - i R_{Re,i} + R_{Im,i}) / 2` of the right sides of the
real Ward identity equals `(s + 1) (γ² / 4) (J - z (z - 1) D₂)`. -/
theorem bpz_wardRHS_combination {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → Distr) (hX : IsEquatorGFF P X) (hγ : 0 < γ) (hγ2 : γ < 2) (M : Ω → Measure ℂ)
    (hM : IsGMCOf P X γ M) (hMm : Measurable M) (hχ : 0 < χ) (hα₁ : α₁ < Q γ)
    (hα₂ : α₂ < Q γ) (hα₃ : α₃ < Q γ) {s : ℝ} (hs : 0 ≤ s) {z : ℂ} (hz0 : z ≠ 0)
    (hz1 : z ≠ 1) :
    ((bpzWardRHS P M γ χ α₁ α₂ α₃ s z Complex.reCLM 1 : ℂ) +
        Complex.I * (bpzWardRHS P M γ χ α₁ α₂ α₃ s z Complex.imCLM 1 : ℂ) -
        Complex.I * (bpzWardRHS P M γ χ α₁ α₂ α₃ s z Complex.reCLM Complex.I : ℂ) +
        (bpzWardRHS P M γ χ α₁ α₂ α₃ s z Complex.imCLM Complex.I : ℂ)) / 2 =
      ((s + 1 : ℝ) : ℂ) * ((γ ^ 2 / 4 : ℝ) : ℂ) *
        ((bpzMomJ P M γ χ α₁ α₂ α₃ s z : ℂ) - z * (z - 1) * bpzMomD2 P M γ χ α₁ α₂ α₃ s z) := by
  have hq1 : 1 ≤ s + 1 := by linarith
  have hgood := bpz_singular_integrable_ae (α₁ := α₁) (α₂ := α₂) (α₃ := α₃) P X hX hγ hγ2 M hM
    hχ hα₁ hα₂ hα₃ hq1 hz0 hz1
  have hdom := bpz_singular_dom_integrable (α₁ := α₁) (α₂ := α₂) (α₃ := α₃) P X hX hγ hγ2 M hM
    hMm hχ hα₁ hα₂ hα₃ hq1 hz0 hz1
  have hkm := measurable_bpzSoftWeight (γ := γ) (χ := χ) (α₁ := α₁) (α₂ := α₂) (α₃ := α₃) 0 z
  have hk0 := bpzSoftWeight_nonneg (γ := γ) (χ := χ) (α₁ := α₁) (α₂ := α₂) (α₃ := α₃) 0 z
  have D : bpzWCR_Data P M (bpzSoftWeight γ χ α₁ α₂ α₃ 0 z) z s :=
    { meas := hMm
      fin := hM.1
      km := hkm
      nonneg := hk0
      s_nonneg := hs
      noAtoms := gmc_noAtoms_ae P X hX γ hγ hγ2 M hM hMm
      regular := bpz_ae_regular P X hX hγ hγ2 M hM z
      sing := hgood.mono fun ω h => h.1
      pos := by
        filter_upwards [hgood] with ω h
        obtain ⟨-, hpos, hfin⟩ := h
        rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hk0)
          hkm.aestronglyMeasurable]
        exact ENNReal.toReal_pos hpos.ne' hfin.ne
      dom := hdom }
  exact bpzWCR_main D hγ.ne' hz0 hz1

end DOZZ.Proofs

end

section

/-! # Wirtinger combinations of the derivative masses

The Wirtinger functional `L ↦ (L 1 − i L i) / 2` on real-linear functionals `ℂ →L[ℝ] ℝ` and its
second-order analogue `B ↦ (B 1 1 − i B 1 i − i B i 1 − B i i) / 4` on real bilinear forms are
continuous real-linear maps into `ℂ`, hence commute with Bochner integration. For `ε = 0`, a
nonnegative measurable weight `w` and a measure `m` with no atom at the root `z`, this turns the
derivative masses `bpzSoftMassDeriv a 0 w m z` and `bpzSoftMassDeriv2 a 0 w m z` into the
meromorphic integrals `a ∫ |x − z|^{2a} w(x) / (z − x) dm(x)` and
`a (a − 1) ∫ |x − z|^{2a} w(x) / (z − x)² dm(x)`. -/

open MeasureTheory

namespace DOZZ.Proofs

attribute [local instance low] bpzNormedAddCommGroupBilin bpzNormedSpaceBilin

/-! ### The Wirtinger functionals -/

/-- The Wirtinger functional `L ↦ (L 1 − i L i)/2` as a continuous real-linear map. -/
def bpzWirtL : (ℂ →L[ℝ] ℝ) →L[ℝ] ℂ :=
  (1 / 2 : ℝ) • (Complex.ofRealCLM.comp (ContinuousLinearMap.apply ℝ ℝ (1 : ℂ)) -
    Complex.I • Complex.ofRealCLM.comp (ContinuousLinearMap.apply ℝ ℝ Complex.I))

/-- The Wirtinger functional evaluated at `L`. -/
theorem bpzWirtL_apply (L : ℂ →L[ℝ] ℝ) :
    bpzWirtL L = (L 1 - Complex.I * L Complex.I) / 2 := by
  simp [bpzWirtL]
  ring

/-- Evaluation of a real bilinear form at a pair of vectors, as a continuous linear functional on
the space of bilinear forms. -/
def bpzEvalBilin (h k : ℂ) : (ℂ →L[ℝ] ℂ →L[ℝ] ℝ) →L[ℝ] ℝ :=
  (ContinuousLinearMap.apply ℝ ℝ k).comp (ContinuousLinearMap.apply ℝ (ℂ →L[ℝ] ℝ) h)

/-- The evaluation functional `bpzEvalBilin h k` evaluates a bilinear form at `(h, k)`. -/
theorem bpzEvalBilin_apply (h k : ℂ) (B : ℂ →L[ℝ] ℂ →L[ℝ] ℝ) : bpzEvalBilin h k B = B h k :=
  rfl

/-- The second Wirtinger functional on real bilinear forms. -/
def bpzWirt2L : (ℂ →L[ℝ] ℂ →L[ℝ] ℝ) →L[ℝ] ℂ :=
  (1 / 4 : ℝ) • (Complex.ofRealCLM.comp (bpzEvalBilin 1 1) -
    Complex.I • Complex.ofRealCLM.comp (bpzEvalBilin 1 Complex.I) -
    Complex.I • Complex.ofRealCLM.comp (bpzEvalBilin Complex.I 1) -
    Complex.ofRealCLM.comp (bpzEvalBilin Complex.I Complex.I))

/-- The second Wirtinger functional evaluated at `B`. -/
theorem bpzWirt2L_apply (B : ℂ →L[ℝ] ℂ →L[ℝ] ℝ) :
    bpzWirt2L B = (B 1 1 - Complex.I * B 1 Complex.I -
      Complex.I * B Complex.I 1 - B Complex.I Complex.I) / 4 := by
  simp [bpzWirt2L, bpzEvalBilin_apply]
  ring

/-- On the rank-one form `(h, k) ↦ L h * L k` the second Wirtinger functional is the square of
the first. -/
theorem bpzWirt2L_smulRight (L : ℂ →L[ℝ] ℝ) : bpzWirt2L (L.smulRight L) = bpzWirtL L ^ 2 := by
  simp only [bpzWirt2L_apply, bpzWirtL_apply, ContinuousLinearMap.smulRight_apply,
    smul_apply, smul_eq_mul]
  push_cast
  linear_combination (-(L Complex.I ^ 2) / 4) * Complex.I_sq

/-! ### Integrability of the meromorphic integrands -/

/-- `|u|^{2a} = ‖u‖^{2a}`, with `|u|` the complex modulus written through `normSq`. -/
theorem bpz_normSq_rpow_eq (a : ℝ) (u : ℂ) : Complex.normSq u ^ a = ‖u‖ ^ (2 * a) := by
  rw [Complex.normSq_eq_norm_sq, ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
  congr 1

/-- Off the root, the modulus of the meromorphic integrand is the weight times a power of the
distance to the root. -/
theorem bpz_norm_div_root_pow (a : ℝ) (n : ℕ) {w : ℝ} (hw : 0 ≤ w) {x z : ℂ} (hxz : x ≠ z) :
    ‖(Complex.normSq (x - z) ^ a * w : ℝ) / (z - x) ^ n‖ =
      w * ‖x - z‖ ^ (2 * a - n) := by
  rw [norm_div, norm_pow, norm_sub_rev, Complex.norm_real, Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (Complex.normSq_nonneg _) a) hw),
    bpz_normSq_rpow_eq, Real.rpow_sub (norm_pos_iff.mpr (sub_ne_zero.mpr hxz)), Real.rpow_natCast]
  field_simp

/-- A measure with no atom at `z` gives full mass to `{x | x ≠ z}`. -/
theorem bpz_ae_ne_of_measure_singleton {m : Measure ℂ} {z : ℂ} (hz : m {z} = 0) :
    ∀ᵐ x ∂m, x ≠ z := by
  rw [ae_iff]
  simpa using hz

/-- The meromorphic integrand is measurable. -/
theorem bpz_measurable_div_root_pow (a : ℝ) {w : ℂ → ℝ} (hw : Measurable w) (z : ℂ) (n : ℕ) :
    Measurable (fun x => (Complex.normSq (x - z) ^ a * w x : ℝ) / (z - x) ^ n) := by
  fun_prop

/-! ### Integrability of the derivative integrands at `ε = 0` -/

/-- For `0 < a ≤ 1` and a measure without an atom at the root `z`, the first-derivative integrand
at `ε = 0` is integrable as soon as `w(x) |x − z|^{2a−1}` is. -/
theorem bpz_integrable_softDeriv_zero {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) {w : ℂ → ℝ}
    (hw : Measurable w) (hw0 : ∀ x, 0 ≤ w x) {m : Measure ℂ} {z : ℂ} (hz : m {z} = 0)
    (hint : Integrable (fun x => w x * ‖x - z‖ ^ (2 * a - 1)) m) :
    Integrable (fun x => w x • bpzSoftDeriv a 0 x z) m := by
  refine Integrable.mono' (hint.const_mul (2 * a))
    (hw.aestronglyMeasurable.smul (bpzSoftDeriv_aestronglyMeasurable a 0 z m)) ?_
  filter_upwards [bpz_ae_ne_of_measure_singleton hz] with x hx
  rw [norm_smul, Real.norm_of_nonneg (hw0 x)]
  refine le_of_le_of_eq (mul_le_mul_of_nonneg_left (norm_bpzSoftDeriv_le_uniform ha ha1 hx) (hw0 x)) ?_
  ring

/-- For `0 < a ≤ 1` and a measure without an atom at the root `z`, the second-derivative
integrand at `ε = 0` is integrable as soon as `w(x) |x − z|^{2a−2}` is. (Its statement involves
the local instance shortcuts for the space of bilinear forms.) -/
theorem bpz_integrable_softDeriv2_zero {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) {w : ℂ → ℝ}
    (hw : Measurable w) (hw0 : ∀ x, 0 ≤ w x) {m : Measure ℂ} {z : ℂ} (hz : m {z} = 0)
    (hint : Integrable (fun x => w x * ‖x - z‖ ^ (2 * a - 2)) m) :
    Integrable (fun x => w x • bpzSoftDeriv2 a 0 x z) m := by
  refine Integrable.mono' (hint.const_mul (4 * a * (1 - a) + 2 * a))
    (hw.aestronglyMeasurable.smul (bpzSoftDeriv2_aestronglyMeasurable a 0 z m)) ?_
  filter_upwards [bpz_ae_ne_of_measure_singleton hz] with x hx
  rw [norm_smul, Real.norm_of_nonneg (hw0 x)]
  refine le_of_le_of_eq (mul_le_mul_of_nonneg_left (norm_bpzSoftDeriv2_le_uniform ha ha1 hx) (hw0 x)) ?_
  ring

/-! ### The Wirtinger combinations of the derivative masses -/

end DOZZ.Proofs

end
