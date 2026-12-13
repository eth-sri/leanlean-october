/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.FourPoint.BPZ.FourPointWardExt
public import DOZZ.FourPoint.BPZ.GCutoff
public import DOZZ.FourPoint.BPZ.WirtingerG

/-! # The four-point Ward identity for the rational function `g(x) = x (x − 1)/(z − x)` -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace DOZZ.Proofs

variable {γ χ α₁ α₂ α₃ : ℝ}

/-- The test function `ℓ ∘ g` is measurable. -/
theorem bpzWardG_measurable (z : ℂ) (ℓ : ℂ →L[ℝ] ℝ) : Measurable (fun x => ℓ (bpzG z x)) :=
  ℓ.continuous.measurable.comp (by unfold bpzG; fun_prop)

private lemma bpzWardG_eventually_eq (z : ℂ) (ℓ : ℂ →L[ℝ] ℝ) {x : ℂ} (hx : x ∈ bpzRegular z) :
    ∀ᶠ n in atTop, (fun y => ℓ (bpzG z y * (bpzCutoffSeq z n y : ℂ))) =ᶠ[𝓝 x] fun y => ℓ (bpzG z y) :=
  (bpzCutoffSeq_eventually_eq_one hx).mono fun _ hn => hn.mono fun _ hy => by simp [hy]

private lemma bpzWardG_fderiv_bound_trunc {z : ℂ} (hz0 : z ≠ 0) (hz1 : z ≠ 1) (ℓ : ℂ →L[ℝ] ℝ) (v : ℂ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ n : ℕ, ∀ x ∈ bpzRegular z,
      |fderiv ℝ (fun y => ℓ (bpzG z y * (bpzCutoffSeq z n y : ℂ)) * bpzTildeWeight γ χ α₁ α₂ z y) x v| ≤
        A * (1 + ‖x - z‖ ^ (-2 : ℝ)) * bpzTildeWeight γ χ α₁ α₂ z x := by
  obtain ⟨A₁, hA₁0, hA₁⟩ := norm_fderiv_bpzG_mul_cutoff_le hz0 hz1
  obtain ⟨A₂, hA₂0, hA₂⟩ := norm_bpzG_div_le hz0 hz1
  set C : ℝ := |γ * χ| + |γ * α₁| + |γ * α₂|
  refine ⟨‖ℓ‖ * ‖v‖ * (C * A₂ + A₁), by positivity, fun n x hx => ?_⟩
  let F : ℂ → ℂ := fun y => bpzG z y * (bpzCutoffSeq z n y : ℂ)
  obtain ⟨L, hL, -, hLn⟩ := bpz_tildeWeight_hasFDerivAt (γ := γ) (χ := χ) (α₁ := α₁) (α₂ := α₂) hx
  have hprod : HasFDerivAt (fun y => ℓ (F y) * bpzTildeWeight γ χ α₁ α₂ z y)
      (ℓ (F x) • L + bpzTildeWeight γ χ α₁ α₂ z x • ℓ.comp (fderiv ℝ F x)) x :=
    (ℓ.hasFDerivAt.comp x (((contDiff_bpzG_mul_cutoff z n).differentiable (by simp)) x).hasFDerivAt).mul hL
  rw [hprod.fderiv]
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, smul_eq_mul]
  set t := bpzTildeWeight γ χ α₁ α₂ z x
  have ht0 : 0 ≤ t := bpzTildeWeight_nonneg z x
  have hdom : ‖F x‖ ≤ ‖bpzG z x‖ := by
    dsimp [F]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (bpzCutoffSeq_nonneg z n x)]
    exact mul_le_of_le_one_right (norm_nonneg _) (bpzCutoffSeq_le_one z n x)
  have hB₁ : ‖F x‖ / ‖x - z‖ + ‖F x‖ / ‖x‖ + ‖F x‖ / ‖x - 1‖ ≤ A₂ * (1 + ‖x - z‖ ^ (-2 : ℝ)) :=
    le_trans (by gcongr) (hA₂ x hx.2.2 hx.1 hx.2.1)
  have hFS : ‖F x‖ * (|γ * χ| / ‖x - z‖ + |γ * α₁| / ‖x‖ + |γ * α₂| / ‖x - 1‖) ≤
      C * (A₂ * (1 + ‖x - z‖ ^ (-2 : ℝ))) := by
    have h1 : ‖F x‖ * (|γ * χ| / ‖x - z‖ + |γ * α₁| / ‖x‖ + |γ * α₂| / ‖x - 1‖) ≤
        C * (‖F x‖ / ‖x - z‖ + ‖F x‖ / ‖x‖ + ‖F x‖ / ‖x - 1‖) := by
      dsimp [C]
      nlinarith [abs_nonneg (γ * χ), abs_nonneg (γ * α₁), abs_nonneg (γ * α₂),
        show 0 ≤ ‖F x‖ / ‖x - z‖ by positivity, show 0 ≤ ‖F x‖ / ‖x‖ by positivity,
        show 0 ≤ ‖F x‖ / ‖x - 1‖ by positivity]
    exact h1.trans (mul_le_mul_of_nonneg_left hB₁ (by positivity))
  have hℓ1 : |ℓ (F x)| ≤ ‖ℓ‖ * ‖F x‖ := by simpa [Real.norm_eq_abs] using ℓ.le_opNorm (F x)
  have hL1 : |L v| ≤ ‖L‖ * ‖v‖ := by simpa [Real.norm_eq_abs] using L.le_opNorm v
  have hℓ2 : |ℓ (fderiv ℝ F x v)| ≤ ‖ℓ‖ * (‖fderiv ℝ F x‖ * ‖v‖) :=
    (by simpa [Real.norm_eq_abs] using ℓ.le_opNorm (fderiv ℝ F x v)).trans
      (mul_le_mul_of_nonneg_left ((fderiv ℝ F x).le_opNorm v) (norm_nonneg _))
  calc |ℓ (F x) * L v + t * ℓ (fderiv ℝ F x v)|
      ≤ |ℓ (F x)| * |L v| + t * |ℓ (fderiv ℝ F x v)| := by
        simpa only [abs_mul, abs_of_nonneg ht0] using abs_add_le (ℓ (F x) * L v) (t * ℓ (fderiv ℝ F x v))
    _ ≤ (‖ℓ‖ * ‖F x‖) * (‖L‖ * ‖v‖) + t * (‖ℓ‖ * (‖fderiv ℝ F x‖ * ‖v‖)) :=
        add_le_add (mul_le_mul hℓ1 hL1 (abs_nonneg _) (by positivity)) (mul_le_mul_of_nonneg_left hℓ2 ht0)
    _ ≤ (‖ℓ‖ * ‖F x‖) * ((t * (|γ * χ| / ‖x - z‖ + |γ * α₁| / ‖x‖ + |γ * α₂| / ‖x - 1‖)) * ‖v‖) +
        t * (‖ℓ‖ * (A₁ * (1 + ‖x - z‖ ^ (-2 : ℝ)) * ‖v‖)) := by gcongr; exact hA₁ n x hx.2.2
    _ = ‖ℓ‖ * ‖v‖ * t * (‖F x‖ * (|γ * χ| / ‖x - z‖ + |γ * α₁| / ‖x‖ + |γ * α₂| / ‖x - 1‖)) +
        ‖ℓ‖ * ‖v‖ * t * (A₁ * (1 + ‖x - z‖ ^ (-2 : ℝ))) := by ring
    _ ≤ ‖ℓ‖ * ‖v‖ * t * (C * (A₂ * (1 + ‖x - z‖ ^ (-2 : ℝ)))) +
        ‖ℓ‖ * ‖v‖ * t * (A₁ * (1 + ‖x - z‖ ^ (-2 : ℝ))) := by gcongr
    _ = _ := by ring

/-- Gradient bound for the Ward test function `ℓ ∘ g` against `k̃`. -/
theorem bpz_g_fderiv_bound {z : ℂ} (hz0 : z ≠ 0) (hz1 : z ≠ 1) (ℓ : ℂ →L[ℝ] ℝ) (v : ℂ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ x ∈ bpzRegular z,
      |fderiv ℝ (fun x => ℓ (bpzG z x) * bpzTildeWeight γ χ α₁ α₂ z x) x v| ≤
        A * (1 + ‖x - z‖ ^ (-2 : ℝ)) * bpzTildeWeight γ χ α₁ α₂ z x := by
  obtain ⟨A, hA0, hA⟩ := bpzWardG_fderiv_bound_trunc (γ := γ) (χ := χ) (α₁ := α₁) (α₂ := α₂) hz0 hz1 ℓ v
  refine ⟨A, hA0, fun x hx => ?_⟩
  obtain ⟨n, hn⟩ := (bpzWardG_eventually_eq z ℓ hx).exists
  rw [← (hn.mono fun y hy => by dsimp only; rw [hy]).fderiv_eq]; exact hA n x hx

private lemma bpzWardG_kern_bound_trunc {z : ℂ} (hz0 : z ≠ 0) (hz1 : z ≠ 1) (ℓ : ℂ →L[ℝ] ℝ) (v : ℂ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ n : ℕ, ∀ x ∈ bpzRegular z, ∀ y ∈ bpzRegular z,
      |(ℓ (bpzG z x * (bpzCutoffSeq z n x : ℂ)) - ℓ (bpzG z y * (bpzCutoffSeq z n y : ℂ))) *
          bpzKern v (x - y)| ≤ A * (1 + ‖x - z‖ ^ (-2 : ℝ) + ‖y - z‖ ^ (-2 : ℝ)) := by
  obtain ⟨A, hA0, hA⟩ := norm_bpzG_mul_cutoff_sub_le hz0 hz1
  refine ⟨‖ℓ‖ * ‖v‖ * A, by positivity, fun n x hx y hy => ?_⟩
  have hB0 : 0 ≤ A * (1 + ‖x - z‖ ^ (-2 : ℝ) + ‖y - z‖ ^ (-2 : ℝ)) := by
    have := bpz_rpow_neg_two_nonneg (norm_nonneg (x - z))
    have := bpz_rpow_neg_two_nonneg (norm_nonneg (y - z)); positivity
  rcases eq_or_ne x y with rfl | hxy
  · rw [sub_self, bpzKern_zero, mul_zero, abs_zero]; nlinarith [norm_nonneg ℓ, norm_nonneg v]
  · have hd : 0 < ‖x - y‖ := norm_pos_iff.2 (sub_ne_zero.2 hxy)
    have h1 : |ℓ (bpzG z x * (bpzCutoffSeq z n x : ℂ)) - ℓ (bpzG z y * (bpzCutoffSeq z n y : ℂ))| ≤
        ‖ℓ‖ * (A * (1 + ‖x - z‖ ^ (-2 : ℝ) + ‖y - z‖ ^ (-2 : ℝ)) * ‖x - y‖) := by
      rw [← map_sub, ← Real.norm_eq_abs]
      exact (ℓ.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hA n x y hx.2.2 hy.2.2) (norm_nonneg _))
    rw [abs_mul]
    exact (mul_le_mul h1 (abs_bpzKern_le v (x - y)) (abs_nonneg _) (by positivity)).trans_eq (by field_simp; ring)

/-- Kernel bound for the Ward test function `ℓ ∘ g`. -/
theorem bpz_g_kern_bound {z : ℂ} (hz0 : z ≠ 0) (hz1 : z ≠ 1) (ℓ : ℂ →L[ℝ] ℝ) (v : ℂ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ x ∈ bpzRegular z, ∀ y ∈ bpzRegular z,
      |(ℓ (bpzG z x) - ℓ (bpzG z y)) * bpzKern v (x - y)| ≤
        A * (1 + ‖x - z‖ ^ (-2 : ℝ) + ‖y - z‖ ^ (-2 : ℝ)) := by
  obtain ⟨A, hA0, hA⟩ := bpzWardG_kern_bound_trunc hz0 hz1 ℓ v
  refine ⟨A, hA0, fun x hx y hy => ?_⟩
  obtain ⟨n, hnx, hny⟩ := ((bpzWardG_eventually_eq z ℓ hx).and (bpzWardG_eventually_eq z ℓ hy)).exists
  have h := hA n x hx y hy; rwa [hnx.eq_of_nhds, hny.eq_of_nhds] at h

/-- The Ward identity for the test function `ℓ ∘ g`, `g(x) = x(x-1)/(z-x)`. -/
theorem bpz_fourPoint_ward_g {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → Distr) (hX : IsEquatorGFF P X) (hγ : 0 < γ) (hγ2 : γ < 2) (M : Ω → Measure ℂ)
    (hM : IsGMCOf P X γ M) (hMm : Measurable M) (hχ : 0 < χ) (hα₁ : α₁ < Q γ)
    (hα₂ : α₂ < Q γ) (hα₃ : α₃ < Q γ) (hs : 0 ≤ fourPointSExp γ (-χ) α₁ α₂ α₃)
    {z : ℂ} (hz0 : z ≠ 0) (hz1 : z ≠ 1) (ℓ : ℂ →L[ℝ] ℝ) (v : ℂ) :
    ∫ ω, (∫ x, bpzSoftWeight γ χ α₁ α₂ α₃ 0 z x ∂M ω) ^ (-(fourPointSExp γ (-χ) α₁ α₂ α₃ + 1)) *
        ∫ x, fderiv ℝ (fun x => ℓ (bpzG z x) * bpzTildeWeight γ χ α₁ α₂ z x) x v *
          normPlus x ^ (γ * (α₁ + α₂ + α₃ - χ)) ∂M ω ∂P =
      ∫ ω, (fourPointSExp γ (-χ) α₁ α₂ α₃ + 1) *
        ((∫ x, bpzSoftWeight γ χ α₁ α₂ α₃ 0 z x ∂M ω) ^
          (-(fourPointSExp γ (-χ) α₁ α₂ α₃ + 1) - 1) *
        (γ ^ 2 * ∫ x, ∫ y, (ℓ (bpzG z x) - ℓ (bpzG z y)) * (bpzSoftWeight γ χ α₁ α₂ α₃ 0 z x *
          bpzSoftWeight γ χ α₁ α₂ α₃ 0 z y) * bpzKern v (x - y) / 2 ∂M ω ∂M ω)) ∂P := by
  obtain ⟨A₁, hA₁0, hA₁⟩ := bpzWardG_fderiv_bound_trunc (γ := γ) (χ := χ) (α₁ := α₁) (α₂ := α₂) hz0 hz1 ℓ v
  obtain ⟨A₂, hA₂0, hA₂⟩ := bpzWardG_kern_bound_trunc hz0 hz1 ℓ v
  have hsupp (n : ℕ) : Function.support (fun x => ℓ (bpzG z x * (bpzCutoffSeq z n x : ℂ))) ⊆ tsupport (bpzCutoffSeq z n) :=
    fun x hx => subset_tsupport _ fun h0 => hx (by simp [h0])
  refine bpz_fourPoint_ward_extend P X hX hγ hγ2 M hM hMm hχ hα₁ hα₂ hα₃ hs hz0 hz1
    (φ := fun x => ℓ (bpzG z x)) (φn := fun n x => ℓ (bpzG z x * (bpzCutoffSeq z n x : ℂ)))
    (fun n => ℓ.contDiff.comp ((contDiff_bpzG_mul_cutoff z n).of_le (by simp)))
    (fun n => (hasCompactSupport_bpzCutoffSeq z n).mono' (hsupp n))
    (fun n => (closure_minimal (hsupp n) (isClosed_tsupport _)).trans (tsupport_bpzCutoffSeq_subset z n))
    (bpzWardG_measurable z ℓ) (fun _ hx => bpzWardG_eventually_eq z ℓ hx) v (A := A₁ + A₂)
    (fun n x hx => (hA₁ n x hx).trans <| mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) (bpzTildeWeight_nonneg z x))
    (fun n x hx y hy => (hA₂ n x hx y hy).trans <| mul_le_mul_of_nonneg_right (by linarith) (by positivity))

end DOZZ.Proofs
