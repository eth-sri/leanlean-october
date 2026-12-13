module
/-
Pole-removal and finite contour argument adapted from McColm TypeIICoverage,
exact pin 2ace9e7c09a69fdcd1edae1ab6deb7cb3b4df1be, MIT.
X, Y and rectangle height R are independent parameters. The actual zeta
function and the existing floor-cutoff mollifier are retained.
-/
public import MathCollab.Density.DetectorMellin
public import MathCollab.Density.AbelZetaGrowth
public import MathCollab.Density.DetectorGamma
public import MathCollab.Density.RectangleResidue

@[expose] public section

open Complex MeasureTheory Set Filter
open MathCollab.Density.ZetaGrowth MathCollab.Density.Contour
open scoped BigOperators Topology
set_option autoImplicit false
noncomputable section
namespace MathCollab.Density

def shiftedRegularizedZeta (ρ s : ℂ) : ℂ :=
  regularizedRiemannZeta (ρ + s)

/-- The analytic quotient which removes the apparent `Γ(s)` singularity at
`s = 0` when `ζ(ρ)=0`. -/
def zetaZeroQuotient (ρ s : ℂ) : ℂ :=
  dslope (shiftedRegularizedZeta ρ) 0 s

/-- Entire numerator on the detector rectangle.  The only remaining pole
of the original contour integrand is represented explicitly by division by
`s - (1 - ρ)`. -/
def detectorContourNumerator (ρ : ℂ) (X Y : ℝ) (s : ℂ) : ℂ :=
  (Y : ℂ) ^ s * Complex.Gamma (s + 1) *
    zetaMollifier X (ρ + s) * zetaZeroQuotient ρ s

/-- The residue crossed at the zeta pole `s = 1 - ρ`. -/
def detectorResidue (ρ : ℂ) (X Y : ℝ) : ℂ :=
  (Y : ℂ) ^ (1 - ρ) * Complex.Gamma (1 - ρ) *
    zetaMollifier X 1

theorem shiftedRegularizedZeta_zero {ρ : ℂ}
    (hρOne : ρ ≠ 1) (hZero : riemannZeta ρ = 0) :
    shiftedRegularizedZeta ρ 0 = 0 := by
  rw [shiftedRegularizedZeta, add_zero, regularizedRiemannZeta,
    Function.update_of_ne hρOne, hZero, mul_zero]

theorem shiftedRegularizedZeta_eq {ρ s : ℂ}
    (hPole : ρ + s ≠ 1) :
    shiftedRegularizedZeta ρ s =
      (s - (1 - ρ)) * riemannZeta (ρ + s) := by
  rw [shiftedRegularizedZeta, regularizedRiemannZeta,
    Function.update_of_ne hPole]
  ring

/-- Away from the two removed points, the analytic numerator divided by its
explicit zeta-pole factor is exactly the original detector integrand. -/
theorem detectorContourNumerator_div_eq_integrand {ρ s : ℂ} {X Y : ℝ}
    (hρOne : ρ ≠ 1) (hZero : riemannZeta ρ = 0)
    (hsZero : s ≠ 0) (hsPole : s ≠ 1 - ρ) :
    detectorContourNumerator ρ X Y s / (s - (1 - ρ)) =
      (Y : ℂ) ^ s * Complex.Gamma s *
        zetaMollifier X (ρ + s) * riemannZeta (ρ + s) := by
  have hR0 := shiftedRegularizedZeta_zero hρOne hZero
  have hShiftPole : ρ + s ≠ 1 := by
    intro h
    apply hsPole
    linear_combination h
  have hSlope := sub_smul_dslope_of_zero hR0 s
  have hQuotient : s * zetaZeroQuotient ρ s =
      (s - (1 - ρ)) * riemannZeta (ρ + s) := by
    simpa [zetaZeroQuotient, shiftedRegularizedZeta_eq hShiftPole,
      smul_eq_mul] using hSlope
  rw [div_eq_iff (sub_ne_zero.mpr hsPole)]
  unfold detectorContourNumerator
  rw [Complex.Gamma_add_one s hsZero]
  calc
    (Y : ℂ) ^ s * (s * Complex.Gamma s) *
          zetaMollifier X (ρ + s) * zetaZeroQuotient ρ s =
        (Y : ℂ) ^ s * Complex.Gamma s *
          zetaMollifier X (ρ + s) *
            (s * zetaZeroQuotient ρ s) := by ring
    _ = (Y : ℂ) ^ s * Complex.Gamma s *
          zetaMollifier X (ρ + s) *
            ((s - (1 - ρ)) * riemannZeta (ρ + s)) := by rw [hQuotient]
    _ = ((Y : ℂ) ^ s * Complex.Gamma s *
          zetaMollifier X (ρ + s) * riemannZeta (ρ + s)) *
            (s - (1 - ρ)) := by ring

/-- Exact residue evaluation at `s = 1 - ρ`. -/
theorem detectorContourNumerator_at_pole {ρ : ℂ} {X Y : ℝ}
    (hρOne : ρ ≠ 1) (hZero : riemannZeta ρ = 0) :
    detectorContourNumerator ρ X Y (1 - ρ) = detectorResidue ρ X Y := by
  let p : ℂ := 1 - ρ
  have hpZero : p ≠ 0 := sub_ne_zero.mpr hρOne.symm
  have hR0 := shiftedRegularizedZeta_zero hρOne hZero
  have hRp : shiftedRegularizedZeta ρ p = 1 := by
    have hρp : ρ + p = 1 := by dsimp [p]; ring
    rw [shiftedRegularizedZeta, hρp, regularizedRiemannZeta]
    simp
  have hSlope := sub_smul_dslope_of_zero hR0 p
  have hQuotient : p * zetaZeroQuotient ρ p = 1 := by
    simpa [zetaZeroQuotient, hRp, smul_eq_mul] using hSlope
  unfold detectorContourNumerator detectorResidue
  change (Y : ℂ) ^ p * Complex.Gamma (p + 1) *
      zetaMollifier X (ρ + p) * zetaZeroQuotient ρ p =
    (Y : ℂ) ^ p * Complex.Gamma p * zetaMollifier X 1
  rw [Complex.Gamma_add_one p hpZero]
  have hρp : ρ + p = 1 := by dsimp [p]; ring
  rw [hρp]
  calc
    (Y : ℂ) ^ p * (p * Complex.Gamma p) *
          zetaMollifier X 1 * zetaZeroQuotient ρ p =
        (Y : ℂ) ^ p * Complex.Gamma p *
          zetaMollifier X 1 * (p * zetaZeroQuotient ρ p) := by ring
    _ = (Y : ℂ) ^ p * Complex.Gamma p * zetaMollifier X 1 := by
      rw [hQuotient, mul_one]

theorem differentiableAt_shiftedRegularizedZeta (ρ s : ℂ) :
    DifferentiableAt ℂ (shiftedRegularizedZeta ρ) s := by
  unfold shiftedRegularizedZeta
  exact (differentiableAt_regularizedRiemannZeta (ρ + s)).comp s
    ((differentiableAt_const (𝕜 := ℂ) ρ).add differentiableAt_id)

theorem differentiableAt_zetaZeroQuotient (ρ s : ℂ) :
    DifferentiableAt ℂ (zetaZeroQuotient ρ) s := by
  have hShift : DifferentiableOn ℂ (shiftedRegularizedZeta ρ) Set.univ :=
    fun z _hz => (differentiableAt_shiftedRegularizedZeta ρ z).differentiableWithinAt
  have hSlope : DifferentiableOn ℂ
      (dslope (shiftedRegularizedZeta ρ) 0) Set.univ :=
    (Complex.differentiableOn_dslope
      (Filter.univ_mem : Set.univ ∈ nhds (0 : ℂ))).2 hShift
  exact differentiableWithinAt_univ.mp (hSlope s (Set.mem_univ s))

/-- The pole-removed numerator is holomorphic throughout the open half-plane
`Re s > -1`, which contains every rectangle used to shift from `1/2` to
`1/2 - Re ρ` in the zero-density range. -/
theorem differentiableOn_detectorContourNumerator {ρ : ℂ} {X Y : ℝ}
    (hY : 0 < Y) :
    DifferentiableOn ℂ (detectorContourNumerator ρ X Y)
      {s : ℂ | -(1 : ℝ) < s.re} := by
  intro s hs
  change -(1 : ℝ) < s.re at hs
  have hBase : (Y : ℂ) ≠ 0 := by exact_mod_cast hY.ne'
  have hPow : DifferentiableAt ℂ (fun z : ℂ => (Y : ℂ) ^ z) s :=
    differentiableAt_id.const_cpow (Or.inl hBase)
  have hGammaNoPole : ∀ m : ℕ, s + 1 ≠ -m := by
    intro m hm
    have hRe := congrArg Complex.re hm
    have hmNonneg : (0 : ℝ) ≤ m := by positivity
    simp at hRe
    linarith
  have hGamma : DifferentiableAt ℂ (fun z : ℂ => Complex.Gamma (z + 1)) s :=
    (Complex.differentiableAt_Gamma (s + 1) hGammaNoPole).comp s
      (differentiableAt_id.add_const 1)
  have hMollifier : DifferentiableAt ℂ
      (fun z : ℂ => zetaMollifier X (ρ + z)) s :=
    (differentiableAt_zetaMollifier X (ρ + s)).comp s
      ((differentiableAt_const (𝕜 := ℂ) ρ).add differentiableAt_id)
  have hQuotient := differentiableAt_zetaZeroQuotient ρ s
  exact (((hPow.mul hGamma).mul hMollifier).mul hQuotient).differentiableWithinAt

set_option maxHeartbeats 800000 in
theorem detector_finite_rectangle_residue_alpha {ρ : ℂ} {X Y R α : ℝ}
    (hY : 0 < Y) (hα : 1/2 ≤ α) (hαβ : α < ρ.re) (hβUpper : ρ.re < 1)
    (hR : |ρ.im| < R) (hZero : riemannZeta ρ = 0) :
    let a : ℝ := α - ρ.re
    RectangleIntegral'
      (fun s => detectorContourNumerator ρ X Y s / (s - (1 - ρ)))
      ((a : ℂ) - (R : ℂ)*I) (((1/2 : ℝ) : ℂ) + (R : ℂ)*I) =
        detectorResidue ρ X Y := by
  let a : ℝ := α - ρ.re
  let z : ℂ := (a : ℂ) - (R : ℂ) * I
  let w : ℂ := ((1 / 2 : ℝ) : ℂ) + (R : ℂ) * I
  let p : ℂ := 1 - ρ
  let N : ℂ → ℂ := detectorContourNumerator ρ X Y
  let f : ℂ → ℂ := fun s => N s / (s - p)
  let g : ℂ → ℂ := dslope N p
  have hγLower := (abs_lt.mp hR).1
  have hγUpper := (abs_lt.mp hR).2
  have hρOne : ρ ≠ 1 := fun h => by have := congrArg Complex.re h; simp at this; linarith
  have hzRe : z.re ≤ w.re := by simp [z, w, a]; linarith
  have hzIm : z.im ≤ w.im := by simp [z, w]; linarith [abs_nonneg ρ.im]
  have hpInterior : Rectangle z w ∈ nhds p := by
    rw [rectangle_mem_nhds_iff, Set.uIoo_of_le hzRe, Set.uIoo_of_le hzIm,
      mem_reProdIm, Set.mem_Ioo, Set.mem_Ioo]
    exact ⟨by simp [p, z, w, a]; constructor <;> linarith, by simp [p, z, w]; constructor <;> linarith⟩
  have hRectSubset : Rectangle z w ⊆ {s : ℂ | -(1 : ℝ) < s.re} := fun s hs => by
    have hsBounds := (mem_Rect hzRe hzIm s).mp hs
    have : z.re = a := by simp [z]
    change -(1 : ℝ) < s.re; dsimp [a] at this; linarith [hsBounds.1]
  have hgHolo : HolomorphicOn g (Rectangle z w) :=
    (Complex.differentiableOn_dslope hpInterior).2 ((differentiableOn_detectorContourNumerator hY).mono hRectSubset)
  have hNp : N p = detectorResidue ρ X Y := by
    simpa [N, p] using detectorContourNumerator_at_pole (X := X) (Y := Y) hρOne hZero
  have hPrincipal : Set.EqOn (f - fun s => detectorResidue ρ X Y / (s - p)) g (Rectangle z w \ {p}) := by
    intro s hs
    have hsp : s ≠ p := by simpa using hs.2
    change f s - detectorResidue ρ X Y / (s - p) = g s
    rw [← hNp]; dsimp [f, g]
    rw [← sub_div, ← sub_smul_dslope N p s, smul_eq_mul, mul_div_cancel_left₀ _ (sub_ne_zero.mpr hsp)]
  simpa [a, z, w, p, N, f, g] using ResidueTheoremOnRectangleWithSimplePole hzRe hzIm hpInterior hgHolo hPrincipal

theorem detector_finite_rectangle_residue_of {ρ : ℂ} {X Y R : ℝ}
    (hY : 0 < Y) (hβLower : 1/2 < ρ.re) (hβUpper : ρ.re < 1)
    (hR : |ρ.im| < R) (hZero : riemannZeta ρ = 0) :
    let a : ℝ := 1/2 - ρ.re
    RectangleIntegral'
      (fun s => detectorContourNumerator ρ X Y s / (s - (1 - ρ)))
      ((a : ℂ) - (R : ℂ)*I) (((1/2 : ℝ) : ℂ) + (R : ℂ)*I) =
        detectorResidue ρ X Y :=
  detector_finite_rectangle_residue_alpha hY le_rfl hβLower hβUpper hR hZero

theorem detector_finite_rectangle_residue {ρ : ℂ} {X Y R : ℝ}
    (hY : 0 < Y) (hβLower : 3/4 ≤ ρ.re) (hβUpper : ρ.re < 1)
    (hR : |ρ.im| < R) (hZero : riemannZeta ρ = 0) :
    let a : ℝ := 1/2 - ρ.re
    RectangleIntegral'
      (fun s => detectorContourNumerator ρ X Y s / (s - (1 - ρ)))
      ((a : ℂ) - (R : ℂ)*I) (((1/2 : ℝ) : ℂ) + (R : ℂ)*I) =
        detectorResidue ρ X Y :=
  detector_finite_rectangle_residue_of hY (by linarith) hβUpper hR hZero

theorem detector_finite_rectangle_kernel_alpha {ρ : ℂ} {X Y R α : ℝ}
    (hY : 0 < Y) (hα : 1/2 ≤ α) (hαβ : α < ρ.re) (hβUpper : ρ.re < 1)
    (hR : |ρ.im| < R) (hZero : riemannZeta ρ = 0) :
    let a : ℝ := α - ρ.re
    RectangleIntegral' (detectorKernel ρ X Y)
      ((a : ℂ)-(R : ℂ)*I) (((1/2 : ℝ) : ℂ)+(R : ℂ)*I) =
        detectorResidue ρ X Y := by
  let a : ℝ := α - ρ.re
  let z : ℂ := (a : ℂ) - (R : ℂ) * I
  let w : ℂ := ((1 / 2 : ℝ) : ℂ) + (R : ℂ) * I
  have hρOne : ρ ≠ 1 := fun h => by have := congrArg Complex.re h; simp at this; linarith
  have hRpos : 0 < R := lt_of_le_of_lt (abs_nonneg _) hR
  have hγLower := (abs_lt.mp hR).1
  have hγUpper := (abs_lt.mp hR).2
  change RectangleIntegral' (detectorKernel ρ X Y) z w = detectorResidue ρ X Y
  rw [← detector_finite_rectangle_residue_alpha (X := X) hY hα hαβ hβUpper hR hZero]
  apply RectangleIntegral'_congr
  intro s hs
  have hsZero : s ≠ 0 := by
    intro hs0; rw [hs0] at hs
    simp only [RectangleBorder, Set.mem_union, Complex.mem_reProdIm, Set.mem_singleton_iff] at hs
    rcases hs with ((h | h) | h) | h
    · have : (0 : ℝ) = -R := by simpa [z, w] using h.2
      linarith
    · have : (0 : ℝ) = a := by simpa [z, w] using h.1
      dsimp [a] at this; linarith
    · have : (0 : ℝ) = R := by simpa [z, w] using h.2
      linarith
    · have : (0 : ℝ) = 1 / 2 := by simpa [z, w] using h.1
      norm_num at this
  have hsPole : s ≠ 1 - ρ := by
    intro hsp; rw [hsp] at hs
    simp only [RectangleBorder, Set.mem_union, Complex.mem_reProdIm, Set.mem_singleton_iff] at hs
    rcases hs with ((h | h) | h) | h
    · have : -ρ.im = -R := by simpa [z, w] using h.2
      linarith
    · have : 1 - ρ.re = a := by simpa [z, w] using h.1
      dsimp [a] at this; linarith
    · have : -ρ.im = R := by simpa [z, w] using h.2
      linarith
    · have : 1 - ρ.re = 1 / 2 := by simpa [z, w] using h.1
      linarith
  exact (detectorContourNumerator_div_eq_integrand hρOne hZero hsZero hsPole).symm

theorem detector_finite_rectangle_kernel_of {ρ : ℂ} {X Y R : ℝ}
    (hY : 0 < Y) (hβLower : 1/2 < ρ.re) (hβUpper : ρ.re < 1)
    (hR : |ρ.im| < R) (hZero : riemannZeta ρ = 0) :
    let a : ℝ := 1/2 - ρ.re
    RectangleIntegral' (detectorKernel ρ X Y)
      ((a : ℂ)-(R : ℂ)*I) (((1/2 : ℝ) : ℂ)+(R : ℂ)*I) =
        detectorResidue ρ X Y :=
  detector_finite_rectangle_kernel_alpha hY le_rfl hβLower hβUpper hR hZero

theorem detector_finite_rectangle_kernel {ρ : ℂ} {X Y R : ℝ}
    (hY : 0 < Y) (hβLower : 3/4 ≤ ρ.re) (hβUpper : ρ.re < 1)
    (hR : |ρ.im| < R) (hZero : riemannZeta ρ = 0) :
    let a : ℝ := 1/2 - ρ.re
    RectangleIntegral' (detectorKernel ρ X Y)
      ((a : ℂ)-(R : ℂ)*I) (((1/2 : ℝ) : ℂ)+(R : ℂ)*I) =
        detectorResidue ρ X Y :=
  detector_finite_rectangle_kernel_of hY (by linarith) hβUpper hR hZero

theorem vertical_contour_shift_of_rectangle (F : ℂ → ℂ) (a b : ℝ) (A : ℂ)
    (hleft : Integrable (fun t : ℝ => F ((a : ℂ) + (t : ℂ) * I)))
    (hright : Integrable (fun t : ℝ => F ((b : ℂ) + (t : ℂ) * I)))
    (hhoriz : ∀ sgn : ℝ, |sgn| = 1 →
      Tendsto (fun R : ℝ => ∫ u in a..b, F ((u : ℂ) + ((sgn * R : ℝ) : ℂ) * I)) atTop (𝓝 0))
    (hrect : ∀ᶠ R : ℝ in atTop,
      RectangleIntegral' F ((a : ℂ) - (R : ℂ) * I) ((b : ℂ) + (R : ℂ) * I) = A) :
    (((1 / (2 * Real.pi) : ℝ) : ℂ) * ∫ t : ℝ, F ((b : ℂ) + (t : ℂ) * I)) =
      A + (((1 / (2 * Real.pi) : ℝ) : ℂ) * ∫ t : ℝ, F ((a : ℂ) + (t : ℂ) * I)) := by
  let Jl : ℂ := ∫ t : ℝ, F ((a : ℂ) + (t : ℂ) * I)
  let Jr : ℂ := ∫ t : ℝ, F ((b : ℂ) + (t : ℂ) * I)
  let c : ℂ := 1 / (2 * Real.pi * I)
  have hl := intervalIntegral_tendsto_integral hleft tendsto_neg_atTop_atBot tendsto_id
  have hr := intervalIntegral_tendsto_integral hright tendsto_neg_atTop_atBot tendsto_id
  have hb := hhoriz (-1) (by norm_num)
  have ht := hhoriz 1 (by norm_num)
  have hlim : Tendsto (fun R : ℝ => RectangleIntegral' F ((a : ℂ) - (R : ℂ) * I)
      ((b : ℂ) + (R : ℂ) * I)) atTop (𝓝 (c * (I * Jr - I * Jl))) := by
    have h := (((hb.sub ht).add (hr.const_smul I)).sub (hl.const_smul I)).const_smul c
    have h0 : c * ((0 - 0 + I * Jr) - I * Jl) = c * (I * Jr - I * Jl) := by ring
    rw [← h0]
    refine h.congr fun R => ?_
    simp only [RectangleIntegral', RectangleIntegral, HIntegral, VIntegral, smul_eq_mul,
      sub_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self, sub_zero,
      add_re, add_zero, sub_im, mul_im, zero_sub, add_im, zero_add]
    congr 2; congr 1; congr 1
    · congr 1; ext u; congr 1; push_cast; ring
    · congr 1; ext u; congr 1; push_cast; ring
  have he := tendsto_nhds_unique hlim ((tendsto_congr' hrect).mpr tendsto_const_nhds)
  change (((1 / (2 * Real.pi) : ℝ) : ℂ) * Jr) = A + (((1 / (2 * Real.pi) : ℝ) : ℂ) * Jl)
  rw [← he]; dsimp [c]; push_cast; field_simp; ring


end MathCollab.Density
