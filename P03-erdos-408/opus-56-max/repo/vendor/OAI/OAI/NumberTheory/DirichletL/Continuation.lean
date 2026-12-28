module

public import Mathlib.Analysis.MellinTransform
public import Mathlib.Analysis.Complex.HalfPlane
public import Mathlib.Analysis.Complex.Convex
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Analytic.Uniqueness
public import OAI.NumberTheory.DirichletL.Supremum

@[expose] public noncomputable section

namespace OAI

open Filter Asymptotics MeasureTheory

open scoped Topology

namespace SevenEighths.Continuation

section
variable (f : ℝ → ℂ)

def signalMellin (c : ℝ) (s)  :=
  mellin f (-(s + c))

def RapidDecayAtZero  :=
  ∀ B : ℝ, f =O[𝓝[>] 0] fun x : ℝ => x ^ B

end

theorem rpow_isBigO_atTop_of_le {a b : ℝ} (h : a ≤ b) :
    (fun x : ℝ => x ^ a) =O[atTop] fun x : ℝ => x ^ b := by
  apply Asymptotics.IsBigO.of_bound 1
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  simpa only [one_mul, Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg (by linarith) _)] using
    Real.rpow_le_rpow_of_exponent_le hx h

theorem common_signal_bound_with_margin (J f : ℝ → ℂ) (β ω σ c)
    (hJ : J =O[atTop] fun x : ℝ => x ^ (7 / 8 + c + ω))
    (herror : (fun x => J x - f x) =O[atTop]
      fun x : ℝ => x ^ (β + c - σ)) :
    f =O[atTop] fun x =>
      x ^ (β + c - Supremum.continuationMargin β ω σ) := by
  simpa only [Supremum.max_signal_exponents] using
    show f =O[atTop] fun x : ℝ => x ^ max (7 / 8 + c + ω) (β + c - σ) by simpa  using (hJ.trans (rpow_isBigO_atTop_of_le (le_max_left (7 / 8 + c + ω) (β + c - σ)))).sub (herror.trans (rpow_isBigO_atTop_of_le (le_max_right (7 / 8 + c + ω) (β + c - σ))))

theorem signalMellin_convergent (f) (a c : ℝ)
    (hlocal : LocallyIntegrableOn f (Set.Ioi 0))
    (htop : f =O[atTop] fun x : ℝ => x ^ (a + c))
    (hzero : RapidDecayAtZero f) {s } (hs : a < s.re) :
    MellinConvergent f (-(s + c)) := by
  apply mellinConvergent_of_isBigO_rpow (a := -(a+c))
    (b := (-(s + c)).re - 1) hlocal
  · simpa  using htop
  · simp only [Complex.neg_re, Complex.add_re, Complex.ofReal_re]
    linarith
  · exact hzero _
  · linarith

theorem signalMellin_analytic (f) (a c)
    (hlocal : LocallyIntegrableOn f (Set.Ioi 0))
    (htop : f =O[atTop] fun x => x ^ (a + c))
    (hzero : RapidDecayAtZero f) :
    AnalyticOnNhd ℂ (signalMellin f c) {s : ℂ | a < s.re} := by
  apply (Complex.analyticOnNhd_iff_differentiableOn (Complex.isOpen_re_gt a)).2
  intro s hs
  exact ((show DifferentiableAt ℂ (mellin f) (-(s + (c : ℂ))) by
      apply mellin_differentiableAt_of_isBigO_rpow (a := -(a+c))
        (b := (-(s + (c : ℂ))).re - 1) hlocal
      · simpa  using htop
      · simp only [Complex.neg_re, Complex.add_re, Complex.ofReal_re]
        grind
      · exact hzero _
      · linarith).comp s ((differentiableAt_id.add_const (c : ℂ)).neg)).differentiableWithinAt

theorem product_identity_on_halfPlane (a b) (L M W : ℂ → ℂ)
    (hL : AnalyticOnNhd ℂ L {s : ℂ | a < s.re})
    (hM : AnalyticOnNhd ℂ M {s : ℂ | a < s.re})
    (hW : AnalyticOnNhd ℂ W {s : ℂ | a < s.re})
    (heq : ∀ s : ℂ, max a b < s.re → L s * M s = W s) :
    Set.EqOn (fun s => L s * M s) W {s : ℂ | a < s.re} := by
  let z : ℂ := (max a b + 1)
  exact (hL.mul hM).eqOn_of_preconnected_of_eventuallyEq hW
    (convex_halfSpace_re_gt a).isPreconnected (show a < z.re by
        dsimp [z]
        grind) (by
        filter_upwards [(Complex.isOpen_re_gt (max a b)).mem_nhds (by
            dsimp [z]
            simp)] with s hs
        grind)

def gaussianMultiplier (H : ℂ → ℂ) (s)  :=
  Complex.exp ((s - 5 / 6) ^ 2) * H s

theorem gaussianMultiplier_ne_zero {H } {s }
    (hH : ‖H s - 1‖ ≤ 1 / 2) : gaussianMultiplier H s ≠ 0 :=
  mul_ne_zero (Complex.exp_ne_zero _) (by
      intro hz
      simp [hz] at hH
      norm_num at hH)

theorem nonzero_of_common_signal (β ω σ c) (hω : 0 < ω)
    (L Lregular R H : ℂ → ℂ) (J f)
    (hL : AnalyticOnNhd ℂ Lregular
      {s : ℂ | β - Supremum.continuationMargin β ω σ < s.re})
    (hR : AnalyticOnNhd ℂ R
      {s : ℂ | β - Supremum.continuationMargin β ω σ < s.re})
    (hH : AnalyticOnNhd ℂ H {s : ℂ | 7 / 8 < s.re})
    (hcontract : ∀ s, 7 / 8 < s.re → ‖H s - 1‖ ≤ 1 / 2)
    (hlocal : LocallyIntegrableOn f (Set.Ioi 0))
    (hzero : RapidDecayAtZero f)
    (hJ : J =O[atTop] fun x => x ^ (7 / 8 + c + ω))
    (herror : (fun x => J x - f x) =O[atTop]
      fun x => x ^ (β + c - σ))
    (heq : ∀ s, max (β - Supremum.continuationMargin β ω σ) 1 < s.re →
      Lregular s * signalMellin f c s = R s * gaussianMultiplier H s)
    {ρ : ℂ} (hρ : β - Supremum.continuationMargin β ω σ < ρ.re)
    (hregular : Lregular ρ = R ρ * L ρ) (hRρ : R ρ ≠ 0) : L ρ ≠ 0 := by
  have hboundary := Supremum.continuation_boundary_gt (β := β) (σ := σ) hω
  have hW := (show AnalyticOnNhd ℂ (gaussianMultiplier H) ({s | β - OAI.SevenEighths.Supremum.continuationMargin β ω σ < s.re}) from ((analyticOnNhd_id.sub analyticOnNhd_const).pow 2).cexp.mul (show AnalyticOnNhd ℂ H {s : ℂ | β - Supremum.continuationMargin β ω σ < s.re} from hH.mono (fun s hs => lt_trans hboundary hs)))
  have htop : f =O[atTop] fun x : ℝ => x ^ (β - OAI.SevenEighths.Supremum.continuationMargin β ω σ + c) := (by
        have hexp : β - Supremum.continuationMargin β ω σ + c =
            β + c - Supremum.continuationMargin β ω σ := by ring
        simpa only [hexp] using common_signal_bound_with_margin J f β ω σ c hJ herror)
  have hWρ := (gaussianMultiplier_ne_zero (hcontract ρ (lt_trans hboundary hρ)))
  have hid := product_identity_on_halfPlane (β - OAI.SevenEighths.Supremum.continuationMargin β ω σ) 1 Lregular _
    _ hL (signalMellin_analytic f (β - OAI.SevenEighths.Supremum.continuationMargin β ω σ) c hlocal htop hzero)
    (hR.mul hW) heq hρ
  grind
