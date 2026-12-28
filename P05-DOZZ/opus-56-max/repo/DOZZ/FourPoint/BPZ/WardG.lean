module

public import DOZZ.FourPoint.BPZ.FourPointWardExt
public import DOZZ.FourPoint.BPZ.GCutoff
public import DOZZ.FourPoint.Reflected.FreezingInput
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import DOZZ.FourPoint.BPZ.FourPointWard
public import DOZZ.FourPoint.BPZ.WardLimitKernel
public import DOZZ.FourPoint.BPZ.GammaAnalytic

@[expose] public section

section

open MeasureTheory ProbabilityTheory Filter Topology

open scoped ENNReal NNReal

namespace DOZZ.Proofs

variable {γ χ α₁ α₂ : ℝ}

/-- The test function `ℓ ∘ g` is measurable. -/
theorem bpzWardG_measurable (z : ℂ) (ℓ : ℂ →L[ℝ] ℝ) : Measurable  fun x => ℓ (bpzG z x)  := by
  fun_prop [bpzG]

/-- The support of the truncation lies in the support of the cutoff. -/
theorem bpzWardG_support_subset (z : ℂ) (n : ℕ) (ℓ : ℂ →L[ℝ] ℝ) :
    Function.support (fun x => ℓ (bpzG z x *  bpzCutoffSeq z n x )) ⊆
      tsupport (bpzCutoffSeq z n) := by
  intro x hx
  refine subset_tsupport _ ?_
  intro h0
  apply hx
  simp [h0]

/-- Near every regular point the truncations eventually agree with `ℓ ∘ g`. -/
theorem bpzWardG_eventually_eq (z : ℂ) (ℓ : ℂ →L[ℝ] ℝ) {x : ℂ} (hx : x ∈ bpzRegular z) :
    ∀ᶠ n in atTop, (fun x => ℓ (bpzG z x *  bpzCutoffSeq z n x )) =ᶠ[𝓝 x]
      fun x => ℓ (bpzG z x) := by
  filter_upwards [ show ∀ᶠ n in atTop, bpzCutoffSeq z n =ᶠ[𝓝 x] fun _ => 1 by
      obtain ⟨R, hR⟩ :=  show ∃ R , ∀ m : ℝ, R ≤ m → bpzCut m z =ᶠ[𝓝 x] fun _ => 1 by
          obtain ⟨hx0, hx1, hxz⟩ := hx
          obtain ⟨d, hdpos, hdz, hd0, hd1⟩ : ∃ d , 0 < d ∧ d ≤ ‖x - z‖ ∧ d ≤ ‖x‖ ∧ d ≤ ‖x - 1‖ :=
            ⟨min _ _, lt_min (norm_pos_iff.2 (sub_ne_zero.2 hxz)) (lt_min (norm_pos_iff.2 hx0) (norm_pos_iff.2 (sub_ne_zero.2 hx1))), by simp,
              by simp, by simp⟩
          refine ⟨max (4 / d) (2 * ‖x‖), fun m hm => ?_⟩
          have hm2  := (le_max_right _ _).trans hm
          have hmd : 4 ≤ m * d := by
            have := (div_le_iff₀ hdpos).1 ((le_max_left _ _).trans hm)
            linarith
          filter_upwards [Metric.ball_mem_nhds x (half_pos hdpos)] with y hy
          have hyx : ‖y - x‖ < d / 2 := by simpa [dist_eq_norm] using hy
          refine bpzCut_eq_one_of_far (by linarith) ?_ ?_ ?_ ?_
          · have := bpz_norm_sub_ge (x := x) (y := y) (c := z)
            nlinarith
          · have := bpz_norm_sub_ge (x := x) (y := y) (c := 0)
            simp only [sub_zero] at this
            nlinarith
          · have := bpz_norm_sub_ge (x := x) (y := y) (c := 1)
            nlinarith
          · have : ‖y‖ ≤ ‖x‖ + ‖y - x‖ := Eq.trans_le (by simp) (norm_add_le _ _)
            linarith 
      obtain ⟨N, hN⟩ := exists_nat_gt R
      filter_upwards [eventually_ge_atTop N] with n hn
      refine hR _ ?_
      have : (N : ℝ) ≤ n := by gcongr
      linarith ] with n hn
  filter_upwards [hn] with y hy
  simp [hy]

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
    bpz_tildeWeight_hasFDerivAt   (α₁ := α₁) (α₂ := α₂) hx
  have hprod : HasFDerivAt (fun y => ℓ _ * _)
      (ℓ _ • L + bpzTildeWeight γ χ α₁ α₂ z x • ℓ.comp (fderiv ℝ F x)) x := (ℓ.hasFDerivAt.comp x hF.hasFDerivAt).mul hL
  rw [hprod.fderiv]
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, smul_eq_mul]
  set t : ℝ := bpzTildeWeight .. with ht
  have ht0 : 0 ≤ t := bpzTildeWeight_nonneg ..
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
    nlinarith
  have hℓ2 : |ℓ (fderiv ℝ F x v)| ≤ ‖ℓ‖ * (‖fderiv ℝ F x‖ * ‖v‖) := by
    have h1 := ℓ.le_opNorm (fderiv ℝ F x v)
    have h2 := (fderiv ℝ F x).le_opNorm v
    rw [Real.norm_eq_abs] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left h2 (norm_nonneg _))
  calc _ ≤ _ := (abs_add_le _ _).trans_eq (by simp_all)
    _ ≤  ‖ℓ‖ * ‖F x‖  * ( t * S  * ‖v‖) + t * (‖ℓ‖ * (B₂ * ‖v‖)) := (add_le_add (mul_le_mul (ℓ.le_opNorm (F x)) (L.le_opNorm v) (abs_nonneg _) (by positivity))
          (mul_le_mul_of_nonneg_left hℓ2 ht0)).trans (by gcongr)
    _ = ‖ℓ‖ * ‖v‖ * t * (‖F x‖ * S) + ‖ℓ‖ * ‖v‖ * t * B₂ := by ring
    _ ≤ ‖ℓ‖ * ‖v‖ * t * (C * B₁) + ‖ℓ‖ * ‖v‖ * t * B₂ := by gcongr
    _ = _ := by ring

/-- A uniform gradient bound for a family `F i` dominated by `g`, with gradients bounded by the
singular weight. -/
theorem bpzWardG_exists_fderiv_bound {z : ℂ} (hz0 : z ≠ 0) (hz1 : z ≠ 1) (ℓ : ℂ →L[ℝ] ℝ) (v : ℂ)
    {ι : Type*} (F : ι → ℂ → ℂ) {A₁ : ℝ} (hA₁ : 0 ≤ A₁)
    (hdiff : ∀ i, ∀ x ∈ bpzRegular z, DifferentiableAt ℝ (F i) x)
    (hdom : ∀ i x, ‖F i x‖ ≤ ‖bpzG z x‖)
    (hgrad : ∀ i, ∀ x ∈ bpzRegular z,
      ‖fderiv ℝ (F i) x‖ ≤ A₁ * (1 + ‖x - z‖ ^ (-2 : ℝ))) :
    ∃ A , 0 ≤ A ∧ ∀ i, ∀ x ∈ bpzRegular z,
      |fderiv ℝ (fun y => ℓ (F i y) * bpzTildeWeight γ χ α₁ α₂ z y) x v| ≤
        A * (1 + ‖x - z‖ ^ (-2 : ℝ)) * bpzTildeWeight γ χ α₁ α₂ z x := by
  obtain ⟨A₂, hA₂0, hA₂⟩ :=  bpz_exists_norm_bpzG_div_le (z := z) 
  refine ⟨‖ℓ‖ * ‖v‖ * ((|γ * χ| + |γ * α₁| + |γ * α₂|) * A₂ + A₁), by positivity, ?_⟩
  intro i x hx
  have hd := hdom i x
  have hb := bpzWardG_abs_fderiv_le (γ := γ) (χ := χ) (α₁ := α₁) (α₂ := α₂) hx ℓ v
    (by fun_prop) (B₁ := A₂ * (1 + ‖x - z‖ ^ (-2 : ℝ))) (B₂ := A₁ * (1 + ‖x - z‖ ^ (-2 : ℝ)))
    (le_trans (by gcongr) (hA₂ x hx.2.2 hx.1 hx.2.1)) (hgrad i x hx)
  linarith

/-- The truncations `ℓ (g χₙ)` satisfy the gradient bound uniformly in `n`. -/
theorem bpzWardG_fderiv_bound_trunc {z : ℂ} (hz0 : z ≠ 0) (hz1 : z ≠ 1) (ℓ : ℂ →L[ℝ] ℝ) (v : ℂ) :
    ∃ A , 0 ≤ A ∧ ∀ n , ∀ x ∈ bpzRegular z,
      |fderiv ℝ (fun x => ℓ (bpzG z x * (bpzCutoffSeq z n x)) *
          bpzTildeWeight γ χ α₁ α₂ z x) x v| ≤
        A * (1 + ‖x - z‖ ^ (-2 : ℝ)) * bpzTildeWeight γ χ α₁ α₂ z x := by
  obtain ⟨A₁, hA₁0, hA₁⟩ := (show ∃ A , 0 ≤ A ∧ ∀ (n : ℕ) (ξ : ℂ), ξ ≠ z → ‖fderiv ℝ (fun x => bpzG .. * (bpzCutoffSeq ..)) ξ‖ ≤ A * (1 + ‖ξ - z‖ ^ (-2 : ℝ)) by
      obtain ⟨A, hA0, hA⟩ := bpz_exists_norm_fderiv_bpzG_mul_bpzCut_le (z := z)
      exact ⟨A, hA0, fun n ξ => hA _ (Nat.cast_add_one_pos n) ξ⟩)
  exact bpzWardG_exists_fderiv_bound     hz0 hz1 ℓ v
    _ hA₁0
    (fun n x _ => ((contDiff_bpzG_mul_cutoff  n).differentiable (by simp)) x)
    (fun n x => by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (show 0 ≤ bpzCutoffSeq .. from bpzCut_nonneg)]
      exact mul_le_of_le_one_right (norm_nonneg _) (bpzCut_le_one  ))
    fun n x hx => hA₁ n x hx.2.2

/-- Gradient bound for the Ward test function `ℓ ∘ g` against `k̃`. -/
theorem bpz_g_fderiv_bound {z : ℂ} (hz0 : z ≠ 0) (hz1 : z ≠ 1) (ℓ : ℂ →L[ℝ] ℝ) (v : ℂ) :
    ∃ A , 0 ≤ A ∧ ∀ x ∈ bpzRegular z,
      |fderiv ℝ (fun x => ℓ (bpzG z x) * bpzTildeWeight γ χ α₁ α₂ z x) x v| ≤
        A * (1 + ‖x - z‖ ^ (-2 : ℝ)) * bpzTildeWeight γ χ α₁ α₂ z x := by
  obtain ⟨A, hA0, hA⟩ := bpzWardG_fderiv_bound_trunc    
    hz0 hz1 ℓ v
  refine ⟨A, hA0, fun x hx => ?_⟩
  obtain ⟨n, hn⟩ := (bpzWardG_eventually_eq z ℓ hx).exists
  rw [← (show (fun y => ℓ (bpzG z y *  bpzCutoffSeq z n y ) *
      bpzTildeWeight γ χ α₁ α₂ z y) =ᶠ[𝓝 x] fun y => ℓ _ *
        bpzTildeWeight .. by
      filter_upwards [hn] with y hy
      grind).fderiv_eq]
  exact hA n x hx

/-- A Lipschitz-type bound `‖a − b‖ ≤ B ‖x − y‖` gives a bound for the kernel pairing. -/
theorem bpzWardG_abs_sub_mul_kern_le (ℓ : ℂ →L[ℝ] ℝ) (v : ℂ) {a b x y : ℂ} {B : ℝ}
    (hB : 0 ≤ B) (h : ‖a - b‖ ≤ B * ‖x - y‖) :
    |(ℓ a - ℓ b) * bpzKern v (x - y)| ≤ ‖ℓ‖ * ‖v‖ * B := by
  have hnn : 0 ≤ ‖ℓ‖ * ‖v‖ * B := by positivity
  rcases eq_or_ne x y with rfl | hxy
  · grind [sub_self, bpzKern_zero]
  · have hd  := norm_pos_iff.2 (sub_ne_zero.2 hxy)
    have h1 : |ℓ a - ℓ b| ≤ ‖ℓ‖ * (B * ‖x - y‖) := by
      rw [← map_sub]
      exact ((Real.norm_eq_abs _).symm.trans_le (ℓ.le_opNorm _)).trans (by gcongr)
    have h2 := abs_bpzKern_le v (x - y)
    rw [abs_mul]
    exact (mul_le_mul h1 h2 (abs_nonneg _) (by positivity)).trans_eq (by field_simp)

/-- The truncations `ℓ (g χₙ)` satisfy the kernel bound uniformly in `n`. -/
theorem bpzWardG_kern_bound_trunc {z : ℂ} (hz0 : z ≠ 0) (hz1 : z ≠ 1) (ℓ : ℂ →L[ℝ] ℝ) (v : ℂ) :
    ∃ A , 0 ≤ A ∧ ∀ n , ∀ x ∈ bpzRegular z, ∀ y ∈ bpzRegular z,
      |(ℓ (bpzG z x *  bpzCutoffSeq z n x ) - ℓ (bpzG z y *  bpzCutoffSeq z n y )) *
          bpzKern v (x - y)| ≤
        A * (1 + ‖x - z‖ ^ (-2 : ℝ) + ‖y - z‖ ^ (-2 : ℝ)) := by
  obtain ⟨A, hA0, hA⟩ :=  show ∃ A : ℝ, 0 ≤ A ∧ ∀ (n : ℕ) (x y : ℂ), x ≠ z → y ≠ z → ‖bpzG z x * (bpzCutoffSeq z n x : ℂ) - bpzG z y * (bpzCutoffSeq z n y : ℂ)‖ ≤ A * (1 + ‖x - z‖ ^ (-2 : ℝ) + ‖y - z‖ ^ (-2 : ℝ)) * ‖x - y‖ by
      obtain ⟨A₂, hA₂0, hA₂⟩ := bpz_exists_norm_fderiv_bpzG_mul_bpzCut_le (z := z)
      obtain ⟨K, hK0, hK⟩ :=  show ∃ K : ℝ, 0 ≤ K ∧ ∀ ξ : ℂ, ξ ≠ z → ‖bpzG z ξ‖ ≤ K * (1 + ‖ξ - z‖ ^ (-2 : ℝ)) * ‖ξ - z‖ from ⟨(1 + ‖z‖) * (1 + ‖z - 1‖), by positivity, fun _ hξ => norm_bpzG_le hξ⟩ 
      refine ⟨4 * A₂ + 4 * K, by positivity, fun n x y hx hy => ?_⟩
      have hm : (0 : ℝ) < (n : ℝ) + 1 := Nat.cast_add_one_pos n
      have hH := (contDiff_bpzG_mul_bpzCut (z := z) hm).differentiable (by simp)
      have hA (ξ : ℂ) : ξ ≠ z →
‖fderiv ℝ ..‖ ≤
 A₂ * (1 + ‖ξ - z‖ ^ (-2 : ℝ)) := hA₂ _ hm ξ
      have sx : 0 ≤ ‖x - z‖ ^ (-2 : ℝ) := bpz_rpow_neg_two_nonneg (norm_nonneg _)
      have sy : 0 ≤ ‖y - z‖ ^ (-2 : ℝ) := bpz_rpow_neg_two_nonneg (norm_nonneg _)
      have hd : 0 ≤ ‖x - y‖ := norm_nonneg _
      show ‖bpzG .. * (bpzCut .. : ℂ) - bpzG .. * (bpzCut .. : ℂ)‖ ≤
        (4 * A₂ + 4 * K) * (1 + ‖x - z‖ ^ (-2) + ‖y - z‖ ^ (-2 : ℝ)) * ‖x - y‖
      by_cases h1 : ‖x - y‖ ≤ ‖x - z‖ / 2
      · refine (bpz_norm_sub_le_near hA₂0 hH hA hx h1).trans ?_
        bound
      by_cases h2 : ‖y - x‖ ≤ ‖y - z‖ / 2
      · have h := bpz_norm_sub_le_near hA₂0 hH hA hy h2
        rw [norm_sub_rev _, norm_sub_rev y x] at h
        refine h.trans ?_
        bound
      · calc _ ≤ _ := (norm_sub_le ..).trans (add_le_add  bpz_norm_bpzG_mul_bpzCut_le   bpz_norm_bpzG_mul_bpzCut_le )
          _ ≤ K * (1 + ‖x - z‖ ^ (-2 : ℝ)) * (2 * ‖x - y‖) +
                K * (1 + ‖y - z‖ ^ (-2 : ℝ)) * (2 * ‖x - y‖) := (add_le_add (hK x hx) (hK y hy)).trans (add_le_add (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) (mul_le_mul_of_nonneg_left (show ‖y - z‖ < 2 * ‖x - y‖ by
            grind [norm_sub_rev]).le (by positivity)))
          _ ≤ (4 * A₂ + 4 * K) * (1 + ‖x - z‖ ^ (-2 : ℝ) + ‖y - z‖ ^ (-2 : ℝ)) * ‖x - y‖ := by
              linarith [mul_nonneg hK0 (mul_nonneg hd sx), mul_nonneg hK0 (mul_nonneg hd sy), mul_nonneg hA₂0 (mul_nonneg hd (add_nonneg (add_nonneg zero_le_one sx) sy))] 
  refine ⟨‖ℓ‖ * ‖v‖ * A, by positivity, fun n x hx y hy => ?_⟩
  have h := bpzWardG_abs_sub_mul_kern_le ℓ v  
    
    (by positivity) (hA n x y hx.2.2 hy.2.2)
  linarith

/-- Kernel bound for the Ward test function `ℓ ∘ g`. -/
theorem bpz_g_kern_bound {z : ℂ} (hz0 : z ≠ 0) (hz1 : z ≠ 1) (ℓ : ℂ →L[ℝ] ℝ) (v : ℂ) :
    ∃ A , 0 ≤ A ∧ ∀ x ∈ bpzRegular z, ∀ y ∈ bpzRegular z,
      |(ℓ (bpzG z x) - ℓ (bpzG z y)) * bpzKern v (x - y)| ≤
        A * (1 + ‖x - z‖ ^ (-2 : ℝ) + ‖y - z‖ ^ (-2 : ℝ)) := by
  obtain ⟨A, hA0, hA⟩ := bpzWardG_kern_bound_trunc hz0 hz1 ℓ v
  refine ⟨A, hA0, fun x hx y hy => ?_⟩
  obtain ⟨n, hnx, hny⟩ := ((bpzWardG_eventually_eq z ℓ hx).and
    (bpzWardG_eventually_eq z ℓ hy)).exists
  grind [hnx.eq_of_nhds, hny.eq_of_nhds]

end DOZZ.Proofs

end
