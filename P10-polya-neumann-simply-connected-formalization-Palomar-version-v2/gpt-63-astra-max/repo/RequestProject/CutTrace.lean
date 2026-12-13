module

public import RequestProject.PhaseComparison
public import RequestProject.TraceVariation

/-! # The cut phase is affine while the cut lies in a spectral gap -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology Asymptotics
open scoped Real InnerProductSpace
namespace PolyaNeumann

private lemma tangent {s : Set ℝ} {x a C : ℝ} (hC : 0 ≤ C) {F : ℝ → ℂ} {φ : ℝ → ℝ}
    (hd : HasDerivAt F (Complex.I / 4 * a) x)
    (h : ∀ y ∈ s, |φ y - φ x - (F y - F x).im| ≤ -C * (F y - F x).re) :
    HasDerivWithinAt (fun t => φ t - a / 4 * t) 0 s x := by
  refine HasDerivWithinAt.of_isLittleO (IsBigO.trans_isLittleO (IsBigO.of_bound (C+1) ?_)
    hd.hasDerivWithinAt.isLittleO)
  filter_upwards [self_mem_nhdsWithin] with y hy
  let z := F y - F x - (y - x) • (Complex.I / 4 * a)
  have hr : z.re = (F y - F x).re := by simp [z,Complex.real_smul]
  have hi : z.im = (F y - F x).im - (y-x)*(a/4) := by simp [z,Complex.real_smul]; ring_nf; simp
  have hh := h y hy
  rw [← hr] at hh
  have hb := mul_le_mul_of_nonneg_left ((neg_le_abs _).trans (Complex.abs_re_le_norm z)) hC
  rw [smul_zero,sub_zero,Real.norm_eq_abs]
  change _ ≤ (C+1)*‖z‖
  apply abs_le.mpr
  constructor <;> linarith [(abs_le.mp hh).1,(abs_le.mp hh).2,
    (abs_le.mp (Complex.abs_im_le_norm z)).1,(abs_le.mp (Complex.abs_im_le_norm z)).2]

theorem cut_phase {γ : ℝ → ℂ} {K : NNReal} (hK : LipschitzWith K γ) (hclosed : γ (2*π) = γ 0)
    {ε δ : ℝ} (hε : ε < 2*π) (hd : 0 < δ) (hδε : δ ≤ ε) (hδ : δ ≤ π)
    {s : Set ℝ} (hs : Convex ℝ s) (hpos : ∀ E ∈ s, 0 ≤ E)
    (h : ∀ E ∈ s, Gap ε δ (monodromyAt γ E)) :
    (∀ E ∈ s, Summable fun i => argCut ε (eigVal (monodromyAt γ E) i)) ∧
    ∀ x ∈ s, ∀ y ∈ s, cutPhaseSum ε (monodromyAt γ y) - cutPhaseSum ε (monodromyAt γ x) =
      (∫ θ in (0:ℝ)..2*π, areaDensity γ θ) / 4 * (y - x) := by
  let U := monodromyAt γ
  obtain ⟨C,hC,hc⟩ := exists_control hd hδ
  have hu x hx := diagonal_monodromy hK hclosed (hpos x hx)
  have hsum (x) (hx : x ∈ s) : Summable fun i => argCut ε (eigVal (U x) i) := by
    obtain ⟨_,hs,-⟩ := trace_path hK hclosed (A := 1) (one_mem _) (eigVec (U x))
    refine hc.summable hC hδε hε (h _ hx) ((hs _ (hpos _ hx)).congr_fun fun i => ?_).summable
    simp [(hu x hx).apply, U, inner_sub_right, inner_smul_right,inner_self_eq_norm_sq_to_K,
      (eigVec _).orthonormal.1]
  refine ⟨hsum,fun x hx y hy => ?_⟩
  let a := ∫ θ in (0:ℝ)..2*π, areaDensity γ θ
  let φ t := cutPhaseSum ε (U t) - a/4*t
  have hφ t (ht : t ∈ s) : HasDerivWithinAt φ 0 s t := by
    obtain ⟨F,hF,hF'⟩ := trace_path hK hclosed (hu _ ht).unitary (eigVec (U t))
    refine tangent (φ := fun r => cutPhaseSum ε (U r)) hC (hF' t rfl) (fun r hr => ?_)
    refine hc.compare (hu t ht) (hu r hr) (h _ ht) (h _ hr) (hsum _ ht) (hsum _ hr)
      (((hF _ (hpos _ hr)).sub (hF _ (hpos _ ht))).congr_fun fun i => ?_)
    simp [U,inner_sub_right]
  have he := hs.norm_image_sub_le_of_norm_hasDerivWithin_le (f' := fun _ => 0) (C := 0)
    hφ (by simp) hx hy
  rw [zero_mul,norm_le_zero_iff,sub_eq_zero] at he
  change cutPhaseSum ε (U y) - cutPhaseSum ε (U x) = a/4*(y-x)
  unfold φ at he; linarith

end PolyaNeumann
