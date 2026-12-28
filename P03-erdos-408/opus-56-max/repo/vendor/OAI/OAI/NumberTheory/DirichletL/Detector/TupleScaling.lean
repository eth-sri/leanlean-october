module

public import OAI.NumberTheory.DirichletL.Detector.MellinScaling
public import OAI.NumberTheory.DirichletL.Detector.SourceTriple

public section

namespace OAI.SevenEighths.ProbePhysical

lemma sourceMellinWeight_subset (W0 W1) (X Y Z Q R)
    (hX : 0<X) (hY : 0<Y) (hZ : 0<Z) (hQ : 0<Q) (hR : 0<R)
    (a x w z) :
    (Q^(-(3/2:ℝ)):ℝ) *a*sourceMellinWeight W0 W1 (X/Q) (Y/Q) (Z*R) x w z=
      sourceMellinWeight W0 W1 X Y Z x w z* Q ^(z-w-1)*a* R ^(x+z-1) := by
  rw [show sourceMellinWeight W0 W1 (X/Q) (Y/Q) (Z*R) x w z= (R:ℂ)^(x+z-1)*sourceMellinWeight W0 W1 (X/Q) (Y/Q) Z x w z by
      unfold sourceMellinWeight
      rw [Complex.ofReal_mul,Complex.mul_cpow_ofReal_nonneg hZ.le hR.le]
      ring]
  calc
    _ = a*R^(x+z-1)*
        ((Q^(-(3/2:ℝ)):ℝ)*sourceMellinWeight W0 W1 (X/Q) (Y/Q) Z x w z) := by ring
    _ = _ := by rw [(show ((Q^(-(3/2:ℝ)):ℝ):ℂ)*sourceMellinWeight W0 W1 (X/Q) (Y/Q) Z x w z= (Q:ℂ)^(z-w-1)*sourceMellinWeight W0 W1 X Y Z x w z by
        have hQc : (Q:ℂ)≠0 := Complex.ofReal_ne_zero.mpr hQ.ne'
        unfold sourceMellinWeight
        rw [Complex.ofReal_div,Complex.ofReal_div,
          Complex.div_cpow_ofReal_nonneg hX.le hQ.le,Complex.div_cpow_ofReal_nonneg hY.le hQ.le,
          Complex.ofReal_cpow hQ.le]
        simp only [div_eq_mul_inv,←Complex.cpow_neg]
        have he : (Q:ℂ)^((-(3/2):ℝ):ℂ)*(Q:ℂ)^(-(1/2-z))*(Q:ℂ)^(-(w-1))=(Q:ℂ)^(z-w-1) := by
          rw [←Complex.cpow_add _ _ hQc,←Complex.cpow_add _ _ hQc]
          congr 1
          push_cast
          ring
        grind)];ring

lemma tuple_norm_pos {K } (p : Fin K→ActualEisensteinCubic.O)
    (hp : ∀i,p i≠0) (J) : 0<elementNorm (∏i∈J,p i) := by
  apply elementNorm_pos
  exact Finset.prod_ne_zero_iff.mpr (fun i _=>hp i)
