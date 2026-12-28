module

public import OAI.NumberTheory.DirichletL.Hecke.DetectorRowCount
public import Mathlib.Analysis.InnerProductSpace.Calculus

public section

namespace OAI

open MeasureTheory Set

namespace SevenEighths.HeckeDetectorRowwise

theorem rowwise_energy {ι } (rows) (F F' : ι→ℝ→ℂ)
    (hF : ∀ i∈rows, Continuous (F i)) (hF' : ∀ i∈rows, Continuous (F' i))
    (hd : ∀ i∈rows, ∀ x, HasDerivAt (F i) (F' i x) x)
    (a b E) (hab : a≤b) (choice : ι→ℝ)
    (hc : ∀ i∈rows, choice i∈Icc a b)
    (henergy : ∀ t∈Icc a b, ∑ i∈rows, ‖F i t‖^2≤E)
    (henergy' : ∀ t∈Icc a b, ∑ i∈rows, ‖F' i t‖^2≤E) :
    ∑ i∈rows, ‖F i (choice i)‖^2≤(1+2*(b-a))*E := by
  have hg (i : ι) (hi : i∈rows) :
      Continuous (fun t => ‖F i t‖^2+‖F' i t‖^2) :=
    by fun_prop
  have hs := Finset.sum_le_sum (fun i hi =>
    show ‖(F i) (choice i)‖^2≤‖(F i) a‖^2+∫ t in a..b, ‖(F i) t‖^2+‖(F' i) t‖^2 by
        have hx := (hc i hi)
        let G : ℝ→ℝ := fun t => ‖(F i) t‖^2+‖(F' i) t‖^2
        have hG : Continuous G := by fun_prop
        have hh := intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le hx.1
          ((hF i hi).norm.pow 2).continuousOn
          (fun t ht => ((hd i hi) t).norm_sq.hasDerivWithinAt)
          hG.continuousOn.integrableOn_Icc
          (fun t ht => by
            have hc := real_inner_le_norm ((F i) t) ((F' i) t)
            nlinarith [sq_nonneg (‖(F i) t‖-‖(F' i) t‖)])
        simp only [Pi.pow_apply] at hh
        linarith [intervalIntegral.integral_mono_interval (μ:=volume) (le_refl a) hx.1 hx.2 (Filter.Eventually.of_forall (fun t => by positivity)) (hG.intervalIntegrable a b)])
  rw [Finset.sum_add_distrib,←intervalIntegral.integral_finsetSum
    (fun i hi => (hg i hi).intervalIntegrable a b)] at hs
  have hm : ∫ t in a..b, ∑ i∈rows, (‖F i t‖^2+‖F' i t‖^2) ≤(b-a)*(2*E) := by
    simpa only [intervalIntegral.integral_const,smul_eq_mul] using intervalIntegral.integral_mono_on (μ:=volume) hab
          ((continuous_finsetSum rows (fun i hi => hg i hi)).intervalIntegrable a b)
          (continuous_const.intervalIntegrable a b)
          (fun t ht => by
            rw [Finset.sum_add_distrib]
            grind)
  nlinarith [henergy a ⟨le_refl a,hab⟩]

theorem rowwise_energy_two {ι } (rows)
    (F : Fin 2→Fin 2→ι→ℝ→ℝ→ℂ)
    (hcont : ∀ j k i, i∈rows → Continuous (Function.uncurry (F j k i)))
    (hdx : ∀ k i, i∈rows → ∀ x y,
      HasDerivAt (fun u => F 0 k i u y) (F 1 k i x y) x)
    (hdy : ∀ j i, i∈rows → ∀ x y,
      HasDerivAt (F j 0 i x) (F j 1 i x y) y)
    (a b c d E) (hab : a≤b) (hcd : c≤d) (px py : ι→ℝ)
    (hpx : ∀ i∈rows, px i∈Icc a b) (hpy : ∀ i∈rows, py i∈Icc c d)
    (henergy : ∀ j k x, x∈Icc a b → ∀ y, y∈Icc c d →
      ∑ i∈rows, ‖F j k i x y‖^2≤E) :
    ∑ i∈rows, ‖F 0 0 i (px i) (py i)‖^2≤
      (1+2*(b-a))*((1+2*(d-c))*E) := by
  have cx (j k : Fin 2) (i : ι) (hi : i∈rows) (y : ℝ) :
      Continuous (fun x => F j k i x y) :=
    by fun_prop
  have cy (j k : Fin 2) (i : ι) (hi : i∈rows) (x : ℝ) :
      Continuous (F j k i x) :=
    by fun_prop
  have he (j : Fin 2) (x : ℝ) (hx : x∈Icc a b) :
      ∑ i∈rows, ‖F j 0 i x _‖^2≤(1+2*(d-c))*E :=
    rowwise_energy rows _ (fun i => F j 1 i x)
      (fun i hi => cy j 0 i hi x) (fun i hi => cy j 1 i hi x)
      (fun i hi y => hdy j i hi x y) c d E hcd py hpy
      (fun y hy => henergy j 0 x hx y hy) (fun y hy => henergy j 1 x hx y hy)
  exact rowwise_energy rows _
    _
    (fun i hi => cx 0 0 i hi _) (fun i hi => cx 1 0 i hi (py i))
    (fun i hi x => hdx 0 i hi x (py i)) a b _ hab px hpx
    (he 0) (he 1)
