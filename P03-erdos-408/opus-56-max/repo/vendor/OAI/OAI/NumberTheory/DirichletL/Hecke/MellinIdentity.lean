module

public import OAI.NumberTheory.DirichletL.Continuation
public import Mathlib.NumberTheory.LSeries.AbstractFuncEq

@[expose] public noncomputable section

namespace OAI

open Set Filter

namespace SevenEighths.HeckeMellinIdentity

def regularized (P : WeakFEPair ℂ) (s)  :=
  s * (s - 1) * P.Λ₀ s - (s - 1) * P.f₀ + s * P.ε * P.g₀

theorem regularized_entire (P : WeakFEPair ℂ) : Differentiable ℂ (regularized P) := by
  unfold regularized
  have hd := P.differentiable_Λ₀
  fun_prop

theorem regularized_eq (P : WeakFEPair ℂ) (hk : P.k = 1) {s }
    (h0 : s ≠ 0) (h1 : s ≠ 1) : regularized P s = s * (s-1) * P.Λ s := by
  unfold regularized WeakFEPair.Λ
  rw [hk]
  simp only [smul_eq_mul, Complex.ofReal_one]
  grind

theorem scaled_eq (P Q : WeakFEPair ℂ) (hP : P.k = 1) (hQ : Q.k = 1)
    (A : ℝ) (hA : 0 < A)
    (hright : ∀ s, 1 < s.re → P.Λ s = (A : ℂ)^(-s) * Q.Λ s)
    {s } (h0 : s ≠ 0) (h1 : s ≠ 1) :
    P.Λ s = (A : ℂ)^(-s) * Q.Λ s := by
  have heq := congr_fun (by
      apply (Complex.analyticOnNhd_univ_iff_differentiable.mpr (regularized_entire P)).eq_of_eventuallyEq
        (Complex.analyticOnNhd_univ_iff_differentiable.mpr (show Differentiable ℂ (fun z => A^(-z) * regularized Q z) from ((differentiable_id.neg).const_cpow
              (Or.inl (Complex.ofReal_ne_zero.mpr hA.ne'))).mul (regularized_entire Q))) (z₀ := (2 : ℂ))
      filter_upwards [(Complex.isOpen_re_gt 1).mem_nhds (by norm_num : (1 : ℝ) < (2 : ℂ).re)] with z hz
      have hz0 : z ≠ 0 := by intro h; norm_num [h] at hz
      have hz1 : z ≠ 1 := by intro h; norm_num [h] at hz
      grind [regularized_eq]) s
  grind [regularized_eq]

theorem eq_of_f (P Q : WeakFEPair ℂ) (hP : P.k = 1) (hQ : Q.k = 1)
    (hf : ∀ t : ℝ, 0 < t → P.f t = Q.f t) (hf₀ : P.f₀ = Q.f₀)
    {s } (h0 : s ≠ 0) (h1 : s ≠ 1) : P.Λ s = Q.Λ s := by
  simpa  using scaled_eq P Q hP hQ 1 zero_lt_one (fun z hz => by
        simp only [Complex.ofReal_one, Complex.one_cpow, one_mul]
        rw [← (P.hasMellin (by linarith)).2, ← (Q.hasMellin (by linarith)).2]
        unfold mellin
        apply MeasureTheory.setIntegral_congr_fun measurableSet_Ioi
        intro t ht
        grind) h0 h1
