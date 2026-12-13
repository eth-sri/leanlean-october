module

public import OAI.NumberTheory.DirichletL.Detector.InitialMajorant

@[expose] public noncomputable section

namespace OAI.SevenEighths.ProbePhysical
open MeasureTheory ProbeMellinBoundary

section
variable (W0 W1 : 𝒮ℂ) (X Y Z : ℝ) (x w z : ℂ)

def sourceScale : ℂ :=
  (X:ℂ)^(1/2-z)*(Z:ℂ)^(x+z-1)*(Y:ℂ)^(w-1)

lemma sourceMellinWeight_eq_scale :
    sourceMellinWeight W0 W1 X Y Z x w z=sourceScale X Y Z x w z*profile W0 W1 x w z := by
  unfold sourceMellinWeight sourceScale profile
  ring

end

section
variable (X Y Z : ℝ) (hX : 0<X) (hY : 0<Y) (hZ : 0<Z)
include hX hY hZ

lemma sourceScale_continuous :
    Continuous fun q : (ℂ × ℂ) × ℂ =>sourceScale X Y Z q.1.1 q.1.2 q.2 := by
  unfold sourceScale
  exact (((by fun_prop : Continuous ((1/2:ℂ)-·.2)).const_cpow <| Or.inl <| Complex.ofReal_ne_zero.mpr hX.ne').mul
    ((by fun_prop : Continuous (fun q : (ℂ × ℂ) × ℂ =>q.1.1+q.2-1)).const_cpow <| Or.inl <| Complex.ofReal_ne_zero.mpr hZ.ne')) |>.mul
      ((by fun_prop : Continuous (fun q : (ℂ × ℂ) × ℂ =>q.1.2-1)).const_cpow <| Or.inl <| Complex.ofReal_ne_zero.mpr hY.ne')

lemma sourceScale_norm (x w z : ℂ) :
    ‖sourceScale X Y Z x w z‖=X^(1/2-z.re)*Z^(x.re+z.re-1)*Y^(w.re-1) := by
  simp only [sourceScale,norm_mul,Complex.norm_cpow_eq_rpow_re_of_pos hX,
    Complex.norm_cpow_eq_rpow_re_of_pos hY,Complex.norm_cpow_eq_rpow_re_of_pos hZ]
  simp

end

variable (W0 W1 : 𝒮ℂ)

theorem sourceMellinWeight_initial_integrable
    (a0 b0 a1 b1 : ℝ) (ha0 : 0<a0) (ha1 : 0<a1)
    (hW0 : Function.support W0⊆Set.Icc a0 b0) (hW1 : Function.support W1⊆Set.Icc a1 b1)
    (X Y Z : ℝ) (hX : 0<X) (hY : 0<Y) (hZ : 0<Z)
    (σ ξ υ : ℝ) (hξ : 0<ξ) :
    Integrable (fun p : HeightSpace=>sourceMellinWeight W0 W1 X Y Z
      ((σ:ℂ)+p.1.1*Complex.I) ((υ:ℂ)+p.2*Complex.I) <| (ξ:ℂ)+p.1.2*Complex.I) heightMeasure := by
  let G := fun p : HeightSpace=>sourceScale X Y Z
    ((σ:ℂ)+p.1.1*Complex.I) ((υ:ℂ)+p.2*Complex.I) <| (ξ:ℂ)+p.1.2*Complex.I
  have hc : Continuous G := by simpa only [G,Function.comp_def] using (sourceScale_continuous X Y Z hX hY hZ |>.comp
    <| show Continuous (fun p : HeightSpace=>(((σ:ℂ)+p.1.1*Complex.I,(υ:ℂ)+p.2*Complex.I),
      (ξ:ℂ)+p.1.2*Complex.I)) by fun_prop)
  have hb (p : HeightSpace) : ‖G p‖≤X^(1/2-ξ)*Z^(σ+ξ-1)*Y^(υ-1)*jointHeight p.1.1 p.1.2 p.2^0 := by
    simp only [G,sourceScale_norm X Y Z hX hY hZ]
    simp
  simpa only [sourceMellinWeight_eq_scale,onLines,G] using
    profile_arithmetic_integrable W0 W1 a0 b0 a1 b1 ha0 ha1 hW0 hW1 σ ξ υ hξ G
      hc.aestronglyMeasurable _ 0 hb

lemma sourceMellinWeight_initial_continuous
    (a1 b1 : ℝ) (ha1 : 0<a1) (hW1 : Function.support W1⊆Set.Icc a1 b1)
    (X Y Z : ℝ) (hX : 0<X) (hY : 0<Y) (hZ : 0<Z)
    (σ ξ υ : ℝ) (hξ : 0<ξ) :
    Continuous fun p : HeightSpace=>sourceMellinWeight W0 W1 X Y Z
      ((σ:ℂ)+p.1.1*Complex.I) ((υ:ℂ)+p.2*Complex.I) <| (ξ:ℂ)+p.1.2*Complex.I := by
  have hc := sourceScale_continuous X Y Z hX hY hZ |>.comp
    <| show Continuous (fun p : HeightSpace=>(((σ:ℂ)+p.1.1*Complex.I,(υ:ℂ)+p.2*Complex.I),
      (ξ:ℂ)+p.1.2*Complex.I)) by fun_prop
  simpa only [Function.comp_def,Pi.mul_def,sourceMellinWeight_eq_scale,onLines] using
    hc.mul <| onLines_continuous W0 W1 a1 b1 ha1 hW1 σ ξ υ hξ

end OAI.SevenEighths.ProbePhysical
