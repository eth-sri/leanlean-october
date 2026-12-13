module
public import ExtendedHB.Detector.Right
public import ExtendedHB.Detector.Left

/- Finite pole-removal adapted from McColm TypeIICoverage, MIT. -/
@[expose] public section
noncomputable section
open Complex MeasureTheory Set Filter MathCollab.Density MathCollab.Density.Contour
open scoped Topology
namespace Montgomery.RationalMoment.RightDetector

set_option maxHeartbeats 800000 in
/-- Finite-height rectangle shift.  The apparent pole at zero has already
been removed, so the rectangle crosses exactly the zeta pole `1 - ρ`. -/
theorem finite_pole {ρ : ℂ} {X Y R : ℝ}
    (hY : 0 < Y) (hβLower : 1/2 < ρ.re) (hβUpper : ρ.re < 1)
    (hR : |ρ.im| < R) (hZero : riemannZeta ρ = 0) :
    let a : ℝ := 1/2 - ρ.re
    RectangleIntegral'
      (fun s => detectorContourNumerator ρ X Y s / (s - (1 - ρ)))
      ((a : ℂ) - (R : ℂ)*I) (((1/2 : ℝ) : ℂ) + (R : ℂ)*I) =
        detectorResidue ρ X Y := by
  let a : ℝ := 1/2 - ρ.re
  let z : ℂ := (a : ℂ) - (R : ℂ) * I
  let w : ℂ := ((1 / 2 : ℝ) : ℂ) + (R : ℂ) * I
  let p : ℂ := 1 - ρ
  let N : ℂ → ℂ := detectorContourNumerator ρ X Y
  let f : ℂ → ℂ := fun s => N s / (s - p)
  let g : ℂ → ℂ := dslope N p
  have hRpos : 0 < R := lt_of_le_of_lt (abs_nonneg _) hR
  have hγLower := (abs_lt.mp hR).1
  have hγUpper := (abs_lt.mp hR).2
  have hρOne : ρ ≠ 1 := by
    intro h
    have hRe := congrArg Complex.re h
    simp at hRe
    linarith
  have hzRe : z.re ≤ w.re := by simp [z, w, a]; linarith
  have hzIm : z.im ≤ w.im := by simp [z, w]; linarith
  have hpInterior : Rectangle z w ∈ nhds p := by
    rw [rectangle_mem_nhds_iff, Set.uIoo_of_le hzRe, Set.uIoo_of_le hzIm,
      mem_reProdIm, Set.mem_Ioo, Set.mem_Ioo]
    constructor
    · simp [p, z, w, a]
      constructor <;> linarith
    · simp [p, z, w]
      constructor <;> linarith
  have hRectSubset : Rectangle z w ⊆ {s : ℂ | -(1 : ℝ) < s.re} := by
    intro s hs
    have hsBounds := (mem_Rect hzRe hzIm s).mp hs
    change -(1 : ℝ) < s.re
    have haLower : -(1 / 2 : ℝ) ≤ a := by dsimp [a]; linarith
    have hzReal : z.re = a := by simp [z]
    linarith [hsBounds.1]
  have hNdiff : DifferentiableOn ℂ N (Rectangle z w) := by
    exact (differentiableOn_detectorContourNumerator hY).mono hRectSubset
  have hgHolo : HolomorphicOn g (Rectangle z w) := by
    exact (Complex.differentiableOn_dslope hpInterior).2 hNdiff
  have hNp : N p = detectorResidue ρ X Y := by
    simpa [N, p] using detectorContourNumerator_at_pole
      (X := X) (Y := Y) hρOne hZero
  have hPrincipal : Set.EqOn
      (f - fun s => detectorResidue ρ X Y / (s - p)) g
      (Rectangle z w \ {p}) := by
    intro s hs
    have hsp : s ≠ p := by simpa using hs.2
    have hSlope := sub_smul_dslope N p s
    change f s - detectorResidue ρ X Y / (s - p) = g s
    rw [← hNp]
    dsimp [f, g]
    rw [← sub_div]
    rw [← hSlope]
    rw [smul_eq_mul, mul_div_cancel_left₀ _ (sub_ne_zero.mpr hsp)]
  have hResidue := ResidueTheoremOnRectangleWithSimplePole
    hzRe hzIm hpInterior hgHolo hPrincipal
  simpa [a, z, w, p, N, f, g] using hResidue


/-- Exact finite shift for the literal kernel; both exceptional points are
strictly interior for every independently chosen R>|Im(rho)|. -/
theorem finite_shift {ρ : ℂ} {X Y R : ℝ}
    (hY : 0 < Y) (hβLower : 1/2 < ρ.re) (hβUpper : ρ.re < 1)
    (hR : |ρ.im| < R) (hZero : riemannZeta ρ = 0) :
    let a : ℝ := 1/2 - ρ.re
    RectangleIntegral' (detectorKernel ρ X Y)
      ((a : ℂ)-(R : ℂ)*I) (((1/2 : ℝ) : ℂ)+(R : ℂ)*I) =
        detectorResidue ρ X Y := by
  let a : ℝ := 1 / 2 - ρ.re
  let z : ℂ := (a : ℂ) - (R : ℂ) * I
  let w : ℂ := ((1 / 2 : ℝ) : ℂ) + (R : ℂ) * I
  have hρOne : ρ ≠ 1 := by
    intro h
    have hRe := congrArg Complex.re h
    simp at hRe
    linarith
  have hRpos : 0 < R := lt_of_le_of_lt (abs_nonneg _) hR
  have hγLower := (abs_lt.mp hR).1
  have hγUpper := (abs_lt.mp hR).2
  have hFinite := finite_pole (X := X) hY hβLower hβUpper hR hZero
  change RectangleIntegral' (detectorKernel ρ X Y) z w =
    detectorResidue ρ X Y
  rw [← hFinite]
  apply RectangleIntegral'_congr
  intro s hs
  apply Eq.symm
  apply detectorContourNumerator_div_eq_integrand hρOne hZero <;>
    intro he <;> rw [he] at hs <;>
    simp only [RectangleBorder,Set.mem_union,Complex.mem_reProdIm,Set.mem_singleton_iff] at hs <;>
    rcases hs with ((h|h)|h)|h <;> simp [z,w,a] at h <;> linarith

theorem horizontal {ρ : ℂ} {X Y ε : ℝ}
    (hY : 1 ≤ Y) (hβ : 1/2 < ρ.re) (hβ' : ρ.re ≤ 1) (hε : |ε| = 1) :
    Tendsto (fun R : ℝ => ∫ u in (1/2-ρ.re)..(1/2 : ℝ),
      detectorKernel ρ X Y ((u : ℂ)+((ε*R : ℝ) : ℂ)*I)) atTop (𝓝 0) := by
  let C : ℝ := 60*Y^(1/2 : ℝ)*(⌊X⌋₊ : ℝ)*(2+|ρ.im|)
  apply squeeze_zero_norm' _ (tendsto_detector_horizontal_majorant C)
  filter_upwards [eventually_ge_atTop (|ρ.im|+1)] with R hR
  have hRpos : 0 < R := by linarith [abs_nonneg ρ.im]
  have he : |ε*R| = R := by rw [abs_mul, hε, one_mul, abs_of_pos hRpos]
  have hlength : |(1/2 : ℝ)-(1/2-ρ.re)| ≤ 1 := by
    rw [show (1/2 : ℝ)-(1/2-ρ.re) = ρ.re by ring,
      abs_of_nonneg (show 0 ≤ ρ.re by linarith)]
    exact hβ'
  have hpoint : ∀ u ∈ Set.uIoc (1/2-ρ.re) (1/2 : ℝ),
      ‖detectorKernel ρ X Y ((u : ℂ)+((ε*R : ℝ) : ℂ)*I)‖ ≤
        C*(1+R)^3*Real.exp (-R) := by
    intro u hu
    rw [Set.uIoc_of_le (by linarith : 1/2-ρ.re ≤ (1/2 : ℝ))] at hu
    have h := norm_detectorKernel_horizontal (ρ := ρ) (X := X) (Y := Y)
      (u := u) (t := ε*R) hY hβ' hu.1.le hu.2 (by rw [he]; exact hR)
    rw [he] at h
    exact h
  have hnonneg : 0 ≤ C*(1+R)^3*Real.exp (-R) := by dsimp [C]; positivity
  have hmul := mul_le_mul_of_nonneg_left hlength hnonneg
  exact (intervalIntegral.norm_integral_le_of_norm_le_const hpoint).trans (by simpa using hmul)

theorem shifted {ρ : ℂ} {X Y : ℝ}
    (hY : 1 ≤ Y) (hβ : 1/2 < ρ.re) (hβ' : ρ.re < 1) (hZero : riemannZeta ρ = 0)
    (hi : Integrable (fun t : ℝ => detectorKernel ρ X Y (((1/2-ρ.re:ℝ):ℂ)+t*I))) :
    smoothedDetector ρ X (1/Y) = detectorResidue ρ X Y + detectorIntegral ρ X Y := by
  let a : ℝ := 1/2-ρ.re
  let F := detectorKernel ρ X Y
  let Jl : ℂ := ∫ t : ℝ, F ((a : ℂ)+(t : ℂ)*I)
  let Jr : ℂ := ∫ t : ℝ, F (((1/2 : ℝ) : ℂ)+(t : ℂ)*I)
  let c : ℂ := 1/(2*Real.pi*I)
  have hYpos : 0 < Y := lt_of_lt_of_le zero_lt_one hY
  have hl := intervalIntegral_tendsto_integral
    hi
    tendsto_neg_atTop_atBot (tendsto_id : Tendsto (fun R : ℝ => R) atTop atTop)
  have hr := intervalIntegral_tendsto_integral
    (right_line (X := X) hYpos hβ).1
    tendsto_neg_atTop_atBot (tendsto_id : Tendsto (fun R : ℝ => R) atTop atTop)
  have hb := horizontal (X := X) hY hβ hβ'.le
    (show |(-1 : ℝ)| = 1 by norm_num)
  have ht := horizontal (X := X) hY hβ hβ'.le
    (show |(1 : ℝ)| = 1 by norm_num)
  have hlim : Tendsto (fun R : ℝ => RectangleIntegral' F
      ((a : ℂ)-(R : ℂ)*I) (((1/2 : ℝ) : ℂ)+(R : ℂ)*I)) atTop
      (𝓝 (c*(I*Jr-I*Jl))) := by
    have h := (((hb.sub ht).add (hr.const_smul I)).sub (hl.const_smul I)).const_smul c
    simpa [RectangleIntegral', RectangleIntegral, HIntegral, VIntegral,
      F, a, Jl, Jr, c, smul_eq_mul] using h
  have heq : ∀ᶠ R : ℝ in atTop, RectangleIntegral' F
      ((a : ℂ)-(R : ℂ)*I) (((1/2 : ℝ) : ℂ)+(R : ℂ)*I) = detectorResidue ρ X Y := by
    filter_upwards [eventually_gt_atTop |ρ.im|] with R hR
    exact finite_shift hYpos hβ hβ' hR hZero
  have he : c*(I*Jr-I*Jl) = detectorResidue ρ X Y :=
    tendsto_nhds_unique hlim ((tendsto_congr' heq).mpr tendsto_const_nhds)
  rw [(right_line hYpos hβ).2]
  change (((1/(2*Real.pi) : ℝ) : ℂ)*Jr) = detectorResidue ρ X Y +
    (((1/(2*Real.pi) : ℝ) : ℂ)*Jl)
  rw [← he]
  dsimp [c]
  push_cast
  field_simp
  ring

theorem residue_small : ∀ᶠ T : ℝ in atTop, ∀ (ρ : ℂ) (X Y : ℝ), 1/2 ≤ ρ.re → ρ.re ≤ 1 →
    T ≤ |ρ.im| → |ρ.im| ≤ 2*T → 0 ≤ X → X ≤ T → 1 ≤ Y → Y ≤ T →
    ‖detectorResidue ρ X Y‖ ≤ 1/8 := by
  have ht := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 3).const_mul 72
  rw [mul_zero] at ht
  filter_upwards [eventually_ge_atTop (1:ℝ),ht.eventually_le_const (by norm_num : (0:ℝ)<1/8)] with T hT hb
  intro ρ X Y hβ hβ' hl hu hx hx' hy hy'
  have ht : 0 < T := by linarith
  have hm := norm_zetaMollifier_le_two_sqrt (s := 1) hx (by norm_num)
  have hg := GammaBounds.norm_Gamma_compactStrip_le_exp
    (a := 1-ρ.re) (t := -ρ.im) (by linarith) (by linarith) (by rw [abs_neg]; linarith)
  rw [show GammaBounds.stripPoint (1-ρ.re) (-ρ.im) = 1-ρ by apply Complex.ext <;> simp [GammaBounds.stripPoint],
    abs_neg,pow_one,neg_one_mul] at hg
  have hs : Real.sqrt X ≤ T := by rw [Real.sqrt_le_iff]; exact ⟨ht.le,by nlinarith⟩
  have hY : Y^(1-ρ.re) ≤ T := (Real.rpow_le_self_of_one_le hy (by linarith)).trans hy'
  unfold detectorResidue
  rw [norm_mul,norm_mul,Complex.norm_cpow_eq_rpow_re_of_pos (by linarith : 0 < Y),Complex.sub_re,Complex.one_re]
  calc
    _ ≤ T*(12*(3*T)*Real.exp (-T))*(2*T) := by gcongr; exact hg.trans (by gcongr <;> linarith); exact hm.trans (by gcongr)
    _ = 72*(T^3*Real.exp (-T)) := by ring
    _ ≤ _ := hb

end Montgomery.RationalMoment.RightDetector
