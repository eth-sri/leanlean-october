module

public import OAI.NumberTheory.DirichletL.Detector.HighRowsCentralSelected

public section

namespace OAI.SevenEighths.ProbeEuler

variable (Q a e : ℝ) (A eta v x w z : ℂ) (hQ : 480≤Q) (ha : (51/100:ℝ)≤a) (ha1 : a≤1) (he : 0<e) (he1 : e≤1/1000) (hA : ‖A‖≤1)
include hQ ha ha1 he he1 hA

lemma unramifiedClosed_central_lower (heta : ‖eta‖≤1) (hv : ‖v‖≤1)
    (hx : x.re=a+16*e) (hw : w.re=1-a-6*e) (hz : z.re=17/50) :
    1/2≤‖unramifiedClosed Q A eta v x w z‖ := by
  have hd := unramifiedClosed_first_region_bound Q A eta v x w z (10*e)
    (by linarith) hA heta hv (by positivity) (by linarith)
    (by linarith) (by linarith) (by linarith)
  have hp : Q^(-1-min (10*e) (1/50))≤Q^(-1:ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by
      grind)
  have hi : Q^(-1:ℝ)≤1/480 := by
    rw [Real.rpow_neg_one,←one_div]
    gcongr
  have ht' := norm_add_le (1-unramifiedClosed Q A eta v x w z)
    (unramifiedClosed Q A eta v x w z)
  rw [sub_add_cancel,norm_one,norm_sub_rev] at ht'
  nlinarith

lemma unramifiedSelected_central_quotient (heta : ‖eta‖=1) (hv : ‖v‖=1)
    (hx : x.re=a+16*e) (hw : w.re=1-a-6*e) (hz : z.re=17/50) :
    ‖unramifiedSelected Q A eta v x w z/unramifiedClosed Q A eta v x w z+star v‖≤
      1440*Q^(-(51/100:ℝ)) := by
  have hh := unramifiedClosed_central_lower Q a e A eta v x w z hQ ha ha1 he he1 hA heta.le hv.le hx hw hz
  have hn : unramifiedClosed Q A eta v x w z≠0 := by
    intro hz;rw [hz,norm_zero] at hh;norm_num at hh
  have hb := show ‖unramifiedSelected Q A eta v x w z+unramifiedClosed Q A eta v x w z*star v‖≤ 720*Q^(-(51/100:ℝ)) by
      have hQ : 4≤Q := (by linarith)
      have hQ0 : 0<Q := by linarith
      have hQ1 : 1≤Q := by linarith
      have hL : 1≤Q^(6*e) := Real.one_le_rpow hQ1 (by positivity)
      obtain ⟨hVT,hDT,hET,hBET⟩ := central_unramified_error_weights Q a e A eta v x w z
        hQ ha ha1 he he1 hA heta.le hv.le hx hw hz
      have hi := selected_phase_identities Q eta v x w hQ0 heta hv
      simpa only [unramifiedSelected,unramifiedClosed,unramifiedMarked] using OAI.SevenEighths.ProbeLocal.central_phase_error_bound (coordV Q z) (coordW Q v w) (coordD Q eta v x)
            (unramifiedMarked Q A eta v x w z) (star eta*(Q:ℂ)^x) ((Q:ℂ)^(-w)) (star v)
            (Q^(6*e)) (Q^(-(51/100:ℝ))) hL (by
                rw [coordV_norm Q hQ0]
                exact rpow_le_half Q _ hQ (by linarith)) ((coordD_norm_le Q hQ0 eta v x heta.le hv.le).trans
                  (rpow_le_half Q _ hQ (by grind))) ((coordW_norm_le Q hQ0 v w hv.le).trans
                  (Real.rpow_le_rpow_of_exponent_le hQ1 (by linarith))) (by
                rw [Complex.norm_cpow_eq_rpow_re_of_pos hQ0,Complex.neg_re]
                exact Real.rpow_le_rpow_of_exponent_le hQ1 (by linarith)) (by rw [norm_star,hv])
            hVT hDT hET hBET hi.1 hi.2
  rw [show unramifiedSelected Q A eta v x w z/unramifiedClosed Q A eta v x w z+star v= (unramifiedSelected Q A eta v x w z+unramifiedClosed Q A eta v x w z*star v)/ unramifiedClosed Q A eta v x w z by field_simp,norm_div]
  apply (div_le_iff₀ (show 0<‖unramifiedClosed Q A eta v x w z‖ by linarith)).mpr
  have ht : 0≤Q^(-(51/100:ℝ)) := Real.rpow_nonneg (by linarith) _
  nlinarith
