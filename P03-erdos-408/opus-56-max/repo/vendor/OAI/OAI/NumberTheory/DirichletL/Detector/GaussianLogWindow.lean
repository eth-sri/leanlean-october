module

public import OAI.NumberTheory.DirichletL.Detector.GaussianFlow

@[expose] public noncomputable section

namespace OAI

open Filter Set MeasureTheory

open scoped ContDiff Topology FourierTransform

namespace SevenEighths.ProbePhysical

lemma gaussianFlow_real_smooth (R) : ContDiff ℝ ∞ (fun s : ℝ=>gaussianFlow R s) := by
  rw [contDiff_iff_contDiffAt]
  intro s
  exact (((gaussianFlow_analytic R _).contDiffAt).restrict_scalars ℝ).comp s Complex.ofRealCLM.contDiff.contDiffAt

variable (V : SchwartzMap ℝ ℂ) (hV : HasCompactSupport (V:ℝ→ℂ))

def gaussianLogWindow (R)  :=
  (hV.mul_right (f':=fun s : ℝ=>gaussianFlow R s)).toSchwartzMap
    (V.smooth'.mul (gaussianFlow_real_smooth R))

@[simp] lemma gaussianLogWindow_apply
    (R s : ℝ) : gaussianLogWindow V hV R s=V s*gaussianFlow R (s:ℂ) := rfl

theorem gaussianLogWindow_fourier_moment
    (L) (hL : 0≤L) (hbox : ∀s,V s≠0→|s|≤L) (a : ℝ) (J) :
    ∃C : ℝ,0<C ∧ ∀R : ℝ,0<R→
      ∫t : ℝ,(1+‖t‖)^J*‖(𝓕 (gaussianLogWindow V hV R)) t‖ ≤C*R^(-a) := by
  let p := (MeasureTheory.volume : MeasureTheory.Measure ℝ).integrablePower
  let K := J+p
  choose B hB hb using fun q : ℕ×ℕ=>show ∃C : ℝ,0<C ∧ ∀R : ℝ,0<R→ SchwartzMap.seminorm ℝ q.1 q.2 (gaussianLogWindow V hV R)≤C*R^(-a) by
      obtain ⟨B,hB,hbound⟩ := show ∃C : ℝ,0<C ∧ ∀R : ℝ,0<R→∀y : ℝ,|y|≤L→ ‖iteratedDeriv q.2 (gaussianLogWindow V hV R) y‖≤C*R^(-a) by
          choose B hB hbound using gaussianFlow_derivative_bound a L hL
          let A (i : ℕ) := SchwartzMap.seminorm ℝ 0 i V
          let C := ∑i∈Finset.range (q.2+1), q.2.choose i *A i*B (q.2-i)
          have hA (i : ℕ) : 0≤A i := apply_nonneg _ _
          have hC : 0≤C := Finset.sum_nonneg (fun i _=>mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hA i)) (hB _).le)
          refine ⟨C+1,by positivity,?_⟩
          intro R hR y hy
          change ‖iteratedDeriv q.2 (fun s=>V s*gaussianFlow R s) y‖≤_
          rw [iteratedDeriv_fun_mul (f:=V) (g:=fun s=>gaussianFlow R s)
            (V.smooth'.contDiffAt.of_le (by simp))
            ((gaussianFlow_real_smooth R).contDiffAt.of_le (by simp))]
          calc
            _ ≤ _ := norm_sum_le _ _
            _ ≤ ∑i∈Finset.range (q.2+1), q.2.choose i *A i *(B (q.2-i)*R^(-a)) := by
              apply Finset.sum_le_sum
              intro i hi
              rw [norm_mul,norm_mul,Complex.norm_natCast]
              have hv : ‖iteratedDeriv i V y‖≤A i := by
                simpa  using SchwartzMap.le_seminorm' ℝ 0 i V y
              exact mul_le_mul (mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg _))
                (hbound _ R hR y hy) (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (hA i))
            _ = C*R^(-a) := by simp only [C,Finset.sum_mul]; grind
            _ ≤ _ := by nlinarith [Real.rpow_pos_of_pos hR (-a)]
      refine ⟨(1+L^q.1)*B,by positivity,?_⟩
      intro R hR
      apply SchwartzMap.seminorm_le_bound' ℝ q.1 q.2 _ (by positivity)
      intro y
      by_cases hy : |y|≤L
      · calc
          _ ≤ L^q.1*(B*R^(-a)) := mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hy q.1)
            (hbound R hR y hy) (norm_nonneg _) (pow_nonneg hL _)
          _ ≤ _ := by nlinarith [mul_pos hB (Real.rpow_pos_of_pos hR (-a))]
      · rw [show iteratedDeriv q.2 (gaussianLogWindow V hV R) y=0 by
          rw [(show gaussianLogWindow V hV R =ᶠ[𝓝 y] fun _=>0 by
              filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds (lt_of_not_ge hy)] with x hx
              grind [gaussianLogWindow_apply]).iteratedDeriv_eq q.2]
          simp,norm_zero,mul_zero]
        positivity
  let C := ∑i∈Finset.range (K+1),(B (0,i)+B (p,i)) +1
  have hC : 0<C := by
    have hh : 0≤∑i∈Finset.range (K+1),(B (0,i)+B (p,i)) :=
      Finset.sum_nonneg (fun i _=>add_nonneg (hB _).le (hB _).le)
    linarith
  let D := 2^J*(FourierBridge.coefficientMomentBound 0 C+FourierBridge.coefficientMomentBound J C)
  have hD : 0≤D := mul_nonneg (by positivity)
    (add_nonneg (FourierBridge.coefficientMomentBound_nonneg _ _ hC.le)
      (FourierBridge.coefficientMomentBound_nonneg _ _ hC.le))
  refine ⟨D+1,by positivity,?_⟩
  intro R hR
  have hcancel : R^a*R^(-a)=1 := by rw [←Real.rpow_add hR]; simp
  have hsource (i : ℕ) (hi : i≤J+(MeasureTheory.volume : MeasureTheory.Measure ℝ).integrablePower) :
      R^a*(SchwartzMap.seminorm ℝ 0 i (gaussianLogWindow V hV R)+
        SchwartzMap.seminorm ℝ p i (gaussianLogWindow V hV R))≤C := by
    calc
      _ ≤ _ :=
        mul_le_mul_of_nonneg_left (add_le_add (hb (0,i) R hR) (hb (p,i) R hR)) (by positivity)
      _ = _ := by grind
      _ ≤ C := show B (0,i)+B (p,i)≤C by
          linarith [Finset.single_le_sum (s:=Finset.range (K+1)) (a:=i) (f:=fun i=>B (0,i)+B (p,i)) (fun i _=>add_nonneg (hB _).le (hB _).le) (Finset.mem_range.mpr (by omega))]
  have hh := FourierBridge.uniform_fourier_one_plus_moment (gaussianLogWindow V hV R) J
    (R^a) C (by positivity) hC.le hsource
  have hp := mul_le_mul_of_nonneg_left hh (Real.rpow_pos_of_pos hR (-a)).le
  rw [←mul_assoc,show R^(-a)*R^a=1 by grind,one_mul] at hp
  exact hp.trans (by nlinarith [Real.rpow_pos_of_pos hR (-a)])
