module

public import OAI.NumberTheory.DirichletL.Hecke.PrimeDyadicEuler

@[expose] public noncomputable section

namespace OAI

open Set Complex

open scoped ContDiff

namespace SevenEighths.HeckePrimeDyadic

open HeckeFamily HeckeDyadic

variable (χ : Character)

def integrand (W)
    (D σ freq : ℝ) (s)  :=
  mellin W s * D ^(s+HeckeDyadic.shift σ freq- 1/2) *
    series χ (s+HeckeDyadic.shift σ freq)

theorem series_differentiableAt_right {s }
    (hs : 1<s.re) : DifferentiableAt ℂ (series χ) s := by
  have ha : AnalyticAt ℂ (LFunction χ) s := by
    apply (Complex.analyticOnNhd_iff_differentiableOn (Complex.isOpen_re_gt 1)).2 ?_ s hs
    intro z hz
    exact (LFunction_differentiableAt χ
      (by intro h; norm_num [h] at hz) (Or.inl (by intro h; norm_num [h] at hz))).differentiableWithinAt
  exact (ha.deriv.neg.div ha (LFunction_ne_zero_of_one_lt_re χ hs)).differentiableAt

variable (W : ℝ → ℂ)

theorem integrand_differentiableAt
    (a b) (ha : 0<a) (hWs : Function.support W⊆Icc a b) (hW : ContDiff ℝ ∞ W)
    (D σ freq) (hD : 0<D) {s }
    (hseries : DifferentiableAt ℂ (series χ) (s+HeckeDyadic.shift σ freq)) :
    DifferentiableAt ℂ (integrand χ W D σ freq) s := by
  apply DifferentiableAt.mul
  · apply DifferentiableAt.mul
    · exact CubicReflectionKernel.compact_source_mellin_differentiable W a b ha hWs hW s
    · exact ((differentiableAt_id.add_const (HeckeDyadic.shift σ freq)).sub_const (1/2)).const_cpow
        (Or.inl (Complex.ofReal_ne_zero.mpr hD.ne'))
  fun_prop

theorem integrand_norm
    (D σ freq) (hD : 0<D) (s) :
    ‖integrand χ W D σ freq s‖ =
      ‖mellin W s‖*D^(s.re+σ-1/2)*‖series χ (s+HeckeDyadic.shift σ freq)‖ := by
  unfold integrand
  rw [norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hD]
  simp
