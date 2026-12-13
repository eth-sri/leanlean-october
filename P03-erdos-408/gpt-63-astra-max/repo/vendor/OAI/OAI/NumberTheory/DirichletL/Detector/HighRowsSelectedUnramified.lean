module

public import OAI.NumberTheory.DirichletL.Detector.HighRowsHolomorphic
public import OAI.NumberTheory.DirichletL.Detector.HighRowsCentralCancellation

@[expose] public noncomputable section

namespace OAI.SevenEighths.ProbeEuler

theorem unramifiedClosed_first_region_bound (Q : ℝ) (A eta v x w z : ℂ) (eps : ℝ)
    (hQ : 4≤Q) (hA : ‖A‖≤1) (heta : ‖eta‖≤1) (hv : ‖v‖≤1)
    (heps : 0<eps) (hx : (51/100:ℝ)≤x.re) (hz : (17/50:ℝ)≤z.re)
    (hw : -(1/100:ℝ)≤w.re) (hxw : 1+eps≤x.re+w.re) :
    ‖unramifiedClosed Q A eta v x w z-1‖≤240*Q^(-1-min eps (1/50:ℝ)) := by
  have hQ0 : 0<Q := by linarith
  have hQ1 : 1≤Q := by linarith
  let V := coordV Q z
  let R := coordR Q A x z
  let W := coordW Q v w
  let D := coordD Q eta v x
  let K := coordK Q eta x w
  let L := Q ^ᵣ (1/100)
  let E := Q^(-(109/100:ℝ))
  let T := Q^(-1-min eps (1/50:ℝ))
  have hL1 : 1≤L := Real.one_le_rpow hQ1 <| by norm_num
  have hT : 0≤T := Real.rpow_nonneg hQ0.le _
  have hV : ‖V‖≤Q^(-(51/25:ℝ)) := by
    rw [show V=coordV Q z from rfl,coordV_norm Q hQ0]
    exact Real.rpow_le_rpow_of_exponent_le hQ1 <| by linarith
  have hR : ‖R‖≤Q^(-(11/10:ℝ)) :=
    coordR_norm_le Q hQ0 A x z hA |>.trans <| Real.rpow_le_rpow_of_exponent_le hQ1 <| by linarith
  have hW : ‖W‖≤L :=
    coordW_norm_le Q hQ0 v w hv |>.trans <| Real.rpow_le_rpow_of_exponent_le hQ1 <| by linarith
  have hD : ‖D‖≤Q^(-(51/100:ℝ)) :=
    coordD_norm_le Q hQ0 eta v x heta hv |>.trans <| Real.rpow_le_rpow_of_exponent_le hQ1 <| by linarith
  have hK : ‖K‖≤Q^(-eps) :=
    coordK_norm_le Q hQ1 eta x w heta |>.trans <| Real.rpow_le_rpow_of_exponent_le hQ1 <| by linarith
  have hVh : ‖V‖≤1/2 := hV.trans <| rpow_le_half Q _ hQ <| by norm_num
  have hRh : ‖R‖≤1/2 := hR.trans <| rpow_le_half Q _ hQ <| by norm_num
  have hDh : ‖D‖≤1/2 := hD.trans <| rpow_le_half Q _ hQ <| by norm_num
  have hqi : ‖(Q:ℂ)⁻¹‖≤1 := by
    rw [norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hQ0,←one_div]
    exact div_le_one hQ0 |>.mpr hQ1
  have hprod (a b aa bb c : ℝ) (ha : 0≤a) (hb : 0≤b)
      (haa : a≤Q^aa) (hbb : b≤Q^bb) (hc : aa+bb≤c) : a*b≤Q^c := by
    calc
      a*b≤Q^aa*Q^bb := mul_le_mul haa hbb hb <| Real.rpow_nonneg hQ0.le _
      _=Q^(aa+bb) := Real.rpow_add hQ0 _ _ |>.symm
      _≤Q^c := Real.rpow_le_rpow_of_exponent_le hQ1 hc
  have hRL : ‖R‖*L≤E := hprod _ _ _ _ _ (norm_nonneg _) (by positivity) hR le_rfl <| by norm_num
  have hKV : ‖K‖*‖V‖≤E := hprod _ _ _ _ _ (norm_nonneg _) (norm_nonneg _) hK hV <| by linarith
  have hRW : ‖R‖*(1+‖W‖)≤2*E := by
    calc
      _≤‖R‖*(2*L) := mul_le_mul_of_nonneg_left (by linarith) <| norm_nonneg _
      _≤2*E := by nlinarith
  let P := markedFactor R V (Q:ℂ)⁻¹ K (-D+W*R) 1
  have hPE : ‖P+D‖≤28*E := by
    have hh := ProbeLocal.unramified_marked_error_bound R V (Q:ℂ)⁻¹ K W D hRh hVh hqi hDh
    dsimp only [P]
    nlinarith
  have hEL : E*L≤T := hprod _ _ _ _ _ (by positivity) (by positivity) le_rfl le_rfl
    <| by have := min_le_right eps (1/50:ℝ);linarith
  have hWE : (1+‖W‖)*‖P+D‖≤56*T := by
    calc
      _≤2*L*(28*E) := mul_le_mul (by linarith) hPE (norm_nonneg _) <| by positivity
      _≤56*T := by nlinarith
  have hDV : ‖D‖*‖V‖≤T := hprod _ _ _ _ _ (norm_nonneg _) (norm_nonneg _) hD hV
    <| by have := min_le_right eps (1/50:ℝ);linarith
  have hVW : ‖V‖*‖W‖≤T := hprod _ _ _ _ _ (norm_nonneg _) (norm_nonneg _) hV hW
    <| by have := min_le_right eps (1/50:ℝ);linarith
  have hDW : ‖D‖*‖W‖≤T := hprod _ _ _ _ _ (norm_nonneg _) (norm_nonneg _)
    (coordD_norm_le Q hQ0 eta v x heta hv) (coordW_norm_le Q hQ0 v w hv)
    <| by have := min_le_left eps (1/50:ℝ);linarith
  have hDVW : ‖D‖*‖V‖*‖W‖≤T := by
    calc
      _ = ‖D‖*‖W‖*‖V‖ := by ring
      _ ≤ ‖D‖*‖W‖ := mul_le_of_le_one_right (by positivity) <| by linarith
      _ ≤ T := hDW
  have hh := ProbeLocal.continuedCorrection_defect_bound V W D P hVh hDh
  change ‖ProbeLocal.continuedCorrection V W D P-1‖≤240*T
  nlinarith

open ProbeLocal

variable (Q : ℝ)

section
variable (A eta v x w z : ℂ)

def unramifiedMarked : ℂ :=
  markedFactor (coordR Q A x z) (coordV Q z) (Q:ℂ)⁻¹ (coordK Q eta x w)
    (-coordD Q eta v x+coordW Q v w*coordR Q A x z) 1

lemma unramifiedMarked_selected_error
    (hQ : 4≤Q) (hA : ‖A‖≤1) (heta : ‖eta‖≤1) (hv : ‖v‖≤1)
    (hx : (7/8:ℝ)≤x.re) (hw : (1/2:ℝ)≤w.re) (hz : (17/50:ℝ)≤z.re) :
    ‖unramifiedMarked Q A eta v x w z+coordD Q eta v x‖≤28 ∧
    ‖star eta*(Q:ℂ)^x‖*‖unramifiedMarked Q A eta v x w z+coordD Q eta v x‖≤28 := by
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
  have hD := coordD_norm_le Q hQ0 eta v x heta hv
  have hW := coordW_norm_le Q hQ0 v w hv |>.trans
    <| Real.rpow_le_one_of_one_le_of_nonpos hQ1 <| by linarith
  have hK := coordK_norm_le Q hQ1 eta x w heta
  have hB : ‖B‖≤Q^x.re := by
    dsimp only [B]
    rw [norm_mul,norm_star,Complex.norm_cpow_eq_rpow_re_of_pos hQ0]
    exact mul_le_of_le_one_left (Real.rpow_nonneg hQ0.le _) heta
  have hRh := hR.trans <| rpow_le_half Q _ hQ <| by linarith
  have hVh : ‖V‖≤1/2 := by rw [hV];exact rpow_le_half Q _ hQ <| by linarith
  have hDh := hD.trans <| rpow_le_half Q _ hQ <| by linarith
  have hqi : ‖(Q:ℂ)⁻¹‖≤1 := by
    rw [norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hQ0,←one_div]
    exact div_le_one hQ0 |>.mpr hQ1
  have hprod (a b aa bb : ℝ) (ha : 0≤a) (hb : 0≤b)
      (haa : a≤Q^aa) (hbb : b≤Q^bb) (he : aa+bb≤0) : a*b≤1 := le_trans (mul_le_mul haa hbb hb <| Real.rpow_nonneg hQ0.le _) <| le_of_eq_of_le (Real.rpow_add hQ0 _ _).symm <| Real.rpow_le_one_of_one_le_of_nonpos hQ1 he
  have hKV := hprod _ _ _ _ (norm_nonneg _) (norm_nonneg _) hK hV.le <| by linarith
  have hBR := hprod _ _ _ _ (norm_nonneg _) (norm_nonneg _) hB hR <| by linarith
  have hKV' : ‖K‖*‖V‖≤Q^(1-x.re-w.re-6*z.re) := le_of_le_of_eq (mul_le_mul hK hV.le (norm_nonneg _) <| Real.rpow_nonneg hQ0.le _) <| by rw [←Real.rpow_add hQ0];congr 1;ring
  have hBKV := hprod _ _ _ _ (norm_nonneg _) (by positivity) hB hKV' <| by linarith
  have hE := unramified_marked_error_bound R V (Q:ℂ)⁻¹ K W D hRh hVh hqi hDh
  change ‖unramifiedMarked Q A eta v x w z+D‖≤_ at hE
  have hE' : ‖unramifiedMarked Q A eta v x w z+D‖≤24*‖R‖+4*(‖K‖*‖V‖) := by
    apply hE.trans
    nlinarith [mul_le_mul_of_nonneg_left hW (norm_nonneg R)]
  constructor
  · linarith
  · have hh := mul_le_mul_of_nonneg_left hE' <| norm_nonneg B
    linarith

def unramifiedSelected : ℂ :=
  compensatedReplacement (coordV Q z) (coordW Q v w) (coordD Q eta v x)
    (unramifiedMarked Q A eta v x w z) (star eta*(Q:ℂ)^x) <| (Q:ℂ)^(-w)

end

lemma selected_phase_identities (eta v x w : ℂ)
    (hQ : 0<Q) (heta : ‖eta‖=1) (hv : ‖v‖=1) :
    star eta*(Q:ℂ)^x*coordD Q eta v x=star v ∧
      star v*coordW Q v w=(Q:ℂ)^(-w) := by
  have hQ0 : (Q:ℂ)≠0 := by exact_mod_cast hQ.ne'
  constructor
  · unfold coordD
    trans star eta*eta*((Q:ℂ)^x*(Q:ℂ)^(-x))*star v
    · ring
    · rw [PrincipalSlotEstimate.unit_phase_inverse eta heta,←Complex.cpow_add _ _ hQ0];simp
  · unfold coordW
    rw [←mul_assoc,PrincipalSlotEstimate.unit_phase_inverse v hv,one_mul]

section
variable (A eta v x w z : ℂ) (hQ : 4≤Q) (hA : ‖A‖≤1) (heta : ‖eta‖=1) (hv : ‖v‖=1)
  (hx : (7/8:ℝ)≤x.re) (hw : (1/2:ℝ)≤w.re) (hz : (17/50:ℝ)≤z.re)
include hQ hA heta hv hx hw hz

lemma unramifiedSelected_error_bound :
    ‖unramifiedSelected Q A eta v x w z+unramifiedClosed Q A eta v x w z*star v‖≤720 := by
  have hQ0 : 0<Q := by linarith
  have hQ1 : 1≤Q := by linarith
  have hV : ‖coordV Q z‖≤1/2 := by
    rw [coordV_norm Q hQ0]
    exact rpow_le_half Q _ hQ <| by linarith
  have hD :=
    coordD_norm_le Q hQ0 eta v x heta.le hv.le |>.trans <| rpow_le_half Q _ hQ <| by linarith
  have hW :=
    coordW_norm_le Q hQ0 v w hv.le |>.trans <| Real.rpow_le_one_of_one_le_of_nonpos hQ1 <| by linarith
  have hq : ‖(Q:ℂ)^(-w)‖≤1 := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hQ0,Complex.neg_re]
    exact Real.rpow_le_one_of_one_le_of_nonpos hQ1 <| by linarith
  have he := unramifiedMarked_selected_error Q A eta v x w z hQ hA heta.le hv.le hx hw hz
  have hi := selected_phase_identities Q eta v x w hQ0 heta hv
  have hh := compensated_phase_error_bound (coordV Q z) (coordW Q v w) (coordD Q eta v x)
    (unramifiedMarked Q A eta v x w z) (star eta*(Q:ℂ)^x) ((Q:ℂ)^(-w)) (star v) 1
    (by norm_num) hV hW hD hq (by linarith) (by linarith)
    (by simpa using he.1) (by simpa using he.2) (by rw [norm_star,hv]) hi.1 hi.2
  simpa only [mul_one,unramifiedSelected,unramifiedClosed,unramifiedMarked] using hh

lemma unramifiedSelected_bound :
    ‖unramifiedSelected Q A eta v x w z‖≤961 := by
  have hd := unramifiedClosed_first_region_bound Q A eta v x w z (1/4) hQ hA heta.le hv.le
    (by norm_num) (by linarith) hz (by linarith) <| by linarith
  have hpow : Q^(-1-min (1/4:ℝ) (1/50))≤1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith) <| by norm_num
  have hH : ‖unramifiedClosed Q A eta v x w z‖≤241 := by
    have hh := norm_add_le (unramifiedClosed Q A eta v x w z-1) (1:ℂ)
    rw [sub_add_cancel,norm_one] at hh
    nlinarith
  have he := unramifiedSelected_error_bound Q A eta v x w z hQ hA heta hv hx hw hz
  have hh := norm_sub_le
    (unramifiedSelected Q A eta v x w z+unramifiedClosed Q A eta v x w z*star v)
    <| unramifiedClosed Q A eta v x w z*star v
  rw [add_sub_cancel_right,norm_mul,norm_star,hv,mul_one] at hh
  linarith

end

variable (v x w z : ℂ)

lemma unramifiedSelected_zero :
    unramifiedSelected Q 0 0 v x w z= -(Q:ℂ)^(-w)*(1-coordV Q z*coordW Q v w) := by
  simp only [unramifiedSelected,unramifiedMarked,coordR,coordD,coordK,zero_mul,
    neg_zero,add_zero,markedFactor,zero_sub,sub_zero,div_one,mul_zero,
    star_zero,compensatedReplacement]
  ring

lemma unramifiedSelected_zero_bound
    (hQ : 4≤Q) (hv : ‖v‖≤1) (hw : (1/2:ℝ)≤w.re) (hz : (17/50:ℝ)≤z.re) :
    ‖unramifiedSelected Q 0 0 v x w z‖≤2 := by
  have hQ0 : 0<Q := by linarith
  have hQ1 : 1≤Q := by linarith
  have hV : ‖coordV Q z‖≤1 := by
    rw [coordV_norm Q hQ0]
    exact Real.rpow_le_one_of_one_le_of_nonpos hQ1 <| by linarith
  have hW :=
    coordW_norm_le Q hQ0 v w hv |>.trans <| Real.rpow_le_one_of_one_le_of_nonpos hQ1 <| by linarith
  have hq : ‖(Q:ℂ)^(-w)‖≤1 := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hQ0,Complex.neg_re]
    exact Real.rpow_le_one_of_one_le_of_nonpos hQ1 <| by linarith
  rw [unramifiedSelected_zero,norm_mul,norm_neg]
  have ht := norm_sub_le (1:ℂ) <| coordV Q z*coordW Q v w
  rw [norm_one,norm_mul] at ht
  have hp : ‖coordV Q z‖*‖coordW Q v w‖≤1 := by nlinarith [norm_nonneg (coordV Q z)]
  nlinarith [norm_nonneg (1-coordV Q z*coordW Q v w)]

end OAI.SevenEighths.ProbeEuler
