module

public import OAI.NumberTheory.DirichletL.Detector.HighRowsSelectedError

@[expose] public noncomputable section

namespace OAI.SevenEighths.ProbeEuler

open ProbeLocal

variable (Q : ℝ)

def unramifiedSelected (A eta v x w z)  :=
  compensatedReplacement (coordV Q z) (coordW Q v w) (coordD Q eta v x)
    (unramifiedMarked Q A eta v x w z) (star eta* Q ^x) (Q ^(-w))

lemma selected_phase_identities (eta v x w)
    (hQ : 0<Q) (heta : ‖eta‖=1) (hv : ‖v‖=1) :
    star eta* Q ^x *coordD Q eta v x=star v ∧
      star v*coordW Q v w= Q ^(-w) := by
  constructor
  · unfold coordD
    calc
      _= star eta*eta *(Q^x*Q^(-x))*star v := by ring
      _=star v := by rw [PrincipalSlotEstimate.unit_phase_inverse eta heta,←Complex.cpow_add _ _ (by exact_mod_cast hQ.ne')];simp
  · unfold coordW
    rw [←mul_assoc,PrincipalSlotEstimate.unit_phase_inverse v hv,one_mul]

lemma unramifiedSelected_bound (A eta v x w z)
    (hQ : 4≤Q) (hA : ‖A‖≤1) (heta : ‖eta‖=1) (hv : ‖v‖=1)
    (hx : 7/8 ≤x.re) (hw : 1/2 ≤w.re) (hz : 17/50 ≤z.re) :
    ‖unramifiedSelected Q A eta v x w z‖≤961 := by
  have hd := unramifiedClosed_first_region_bound Q A eta v x w z (1/4) hQ hA heta.le hv.le
    (by norm_num) (by linarith) hz (by linarith) (by linarith)
  have hpow : Q^(-1-min (1/4:ℝ) (1/50))≤1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
  have hH : ‖unramifiedClosed Q A eta v x w z‖≤241 := by
    have hh := norm_add_le (unramifiedClosed Q A eta v x w z-1) (1:ℂ)
    rw [sub_add_cancel,norm_one] at hh
    nlinarith
  have he := show ‖unramifiedSelected Q A eta v x w z+unramifiedClosed Q A eta v x w z*star v‖≤720 by
      have hQ0 : 0<Q := by linarith
      have hQ1 : 1≤Q := by linarith
      have hV : ‖coordV Q z‖≤1/2 := by
        rw [coordV_norm Q hQ0]
        exact rpow_le_half Q _ hQ (by linarith)
      have hD : ‖coordD Q eta v x‖≤1/2 :=
        (coordD_norm_le Q hQ0 eta v x heta.le hv.le).trans (rpow_le_half Q _ hQ (by linarith))
      have hW : ‖coordW Q v w‖≤1 :=
        (coordW_norm_le Q hQ0 v w hv.le).trans (Real.rpow_le_one_of_one_le_of_nonpos hQ1 (by linarith))
      have hq : ‖(Q:ℂ)^(-w)‖≤1 := by
        rw [Complex.norm_cpow_eq_rpow_re_of_pos hQ0,Complex.neg_re]
        exact Real.rpow_le_one_of_one_le_of_nonpos hQ1 (by linarith)
      have he := show ‖unramifiedMarked Q A eta v x w z+coordD Q eta v x‖≤28 ∧ ‖star eta*(Q:ℂ)^x‖*‖unramifiedMarked Q A eta v x w z+coordD Q eta v x‖≤28 by
          have heta := heta.le
          have hv := hv.le
          have hQ0 : 0<Q := by linarith
          have hQ1 : 1≤Q := by linarith
          let R := coordR Q A x z
          let V := coordV Q z
          let W := coordW Q v w
          let D := coordD Q eta v x
          let K := coordK Q eta x w
          let B := star eta*(Q:ℂ)^x
          have hR := coordR_norm_le Q hQ0 A x z hA
          have hV := coordV_norm Q hQ0 z
          have hK := coordK_norm_le Q hQ1 eta x w heta
          have hB : ‖B‖≤Q^x.re := by
            dsimp only [B]
            rw [norm_mul,norm_star,Complex.norm_cpow_eq_rpow_re_of_pos hQ0]
            exact mul_le_of_le_one_left (Real.rpow_nonneg hQ0.le _) heta
          have hRh : ‖R‖≤1/2 := hR.trans (rpow_le_half Q _ hQ (by linarith))
          have hVh : ‖V‖≤1/2 := by rw [hV];exact rpow_le_half Q _ hQ (by linarith)
          have hqi : ‖(Q:ℂ)⁻¹‖≤1 := by
            rw [norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hQ0,←one_div]
            exact (div_le_one hQ0).mpr hQ1
          have hprod (a b aa bb : ℝ) (ha : 0≤a) (hb : 0≤b)
              (haa : a≤Q^aa) (hbb : b≤Q^bb) (he : aa+bb≤0) : a*b≤1 := by
            calc
              _≤_ := mul_le_mul haa hbb hb (Real.rpow_nonneg hQ0.le _)
              _=_ := (Real.rpow_add hQ0 _ _).symm
              _≤1 := Real.rpow_le_one_of_one_le_of_nonpos hQ1 he
          have hKV : ‖K‖*‖V‖≤1 := hprod _ _ _ _ (norm_nonneg _) (norm_nonneg _) hK hV.le (by linarith)
          have hBR : ‖B‖*‖R‖≤1 := hprod _ _ _ _ (norm_nonneg _) (norm_nonneg _) hB hR (by linarith)
          have hBKV : ‖B‖*(‖K‖*‖V‖)≤1 := hprod _ _ _ _ (norm_nonneg _) (by positivity) hB (show ‖K‖*‖V‖≤Q^(1-x.re-w.re-6*z.re) by
              calc
                _≤_ := mul_le_mul hK hV.le (norm_nonneg _) (Real.rpow_nonneg hQ0.le _)
                _=_ := by rw [←Real.rpow_add hQ0];ring) (by linarith)
          have hE := unramified_marked_error_bound R V Q⁻¹ K W D hRh hVh hqi ((coordD_norm_le Q hQ0 eta v x heta hv).trans (rpow_le_half Q _ hQ (by linarith)))
          change ‖unramifiedMarked Q A eta v x w z+D‖≤_ at hE
          have hE' : ‖unramifiedMarked Q A eta v x w z+D‖≤24*‖R‖+4*(‖K‖*‖V‖) := by
            apply hE.trans
            nlinarith [mul_le_mul_of_nonneg_left ((coordW_norm_le Q hQ0 v w hv).trans
                  (Real.rpow_le_one_of_one_le_of_nonpos hQ1 (by linarith))) (norm_nonneg R)]
          constructor
          · grind
          · have hh := mul_le_mul_of_nonneg_left hE' (norm_nonneg B)
            grind
      have hi := selected_phase_identities Q eta v x w hQ0 heta hv
      simpa only [mul_one,unramifiedSelected,unramifiedClosed,unramifiedMarked] using compensated_phase_error_bound (coordV Q z) (coordW Q v w) (coordD Q eta v x)
            (unramifiedMarked Q A eta v x w z) (star eta*(Q:ℂ)^x) ((Q:ℂ)^(-w)) (star v) 1
            (by norm_num) hV hW hD hq (by linarith) (by linarith)
            (by simpa using he.1) (by simpa using he.2) (by rw [norm_star,hv]) hi.1 hi.2
  have hh := norm_sub_le
    (unramifiedSelected Q A eta v x w z+unramifiedClosed Q A eta v x w z*star v)
    (unramifiedClosed Q A eta v x w z*star v)
  rw [add_sub_cancel_right,norm_mul,norm_star,hv,mul_one] at hh
  linarith

variable (v x w z : ℂ)

lemma unramifiedSelected_zero :
    unramifiedSelected Q 0 0 v x w z= - Q ^(-w)*(1-coordV Q z*coordW Q v w) := by
  simp only [unramifiedSelected,unramifiedMarked,coordR,coordD,coordK,zero_mul,
    neg_zero,add_zero,markedFactor,zero_sub,sub_zero,div_one,mul_zero,
    star_zero,compensatedReplacement]
  ring

lemma unramifiedSelected_zero_bound
    (hQ : 4≤Q) (hv : ‖v‖≤1) (hw : 1/2 ≤w.re) (hz : 17/50 ≤z.re) :
    ‖unramifiedSelected Q 0 0 v x w z‖≤2 := by
  have hQ0 : 0<Q := by linarith
  have hQ1 : 1≤Q := by linarith
  have hV : ‖coordV Q z‖≤1 := by
    rw [coordV_norm Q hQ0]
    exact Real.rpow_le_one_of_one_le_of_nonpos hQ1 (by linarith)
  have hW : ‖coordW Q v w‖≤1 :=
    (coordW_norm_le Q hQ0 v w hv).trans (Real.rpow_le_one_of_one_le_of_nonpos hQ1 (by linarith))
  have hq : ‖(Q:ℂ)^(-w)‖≤1 := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hQ0,Complex.neg_re]
    exact Real.rpow_le_one_of_one_le_of_nonpos hQ1 (by linarith)
  rw [unramifiedSelected_zero,norm_mul,norm_neg]
  have ht := norm_sub_le 1 (coordV Q z*coordW Q v w)
  rw [norm_one,norm_mul] at ht
  have hp : ‖coordV Q z‖*‖coordW Q v w‖≤1 := by nlinarith [norm_nonneg (coordV Q z)]
  nlinarith [norm_nonneg (1-coordV Q z*coordW Q v w)]
