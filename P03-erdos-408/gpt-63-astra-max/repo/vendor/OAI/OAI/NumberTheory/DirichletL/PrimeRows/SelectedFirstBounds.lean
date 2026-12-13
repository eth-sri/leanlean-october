module

public import OAI.NumberTheory.DirichletL.PrimeRows.SelectedAnalytic
public import OAI.NumberTheory.DirichletL.PrimeRows.MarkedExclusions

@[expose] public noncomputable section

namespace OAI.SevenEighths.ProbeHighRowFamily

section
open scoped Classical Topology
open HeckeFamily HeckeInverseAmplification ProbePhysical ProbeEuler CanonicalQuadraticSieve
open CanonicalRowCompletion

variable (η : Character) (u : FreeRow) (P : PrimeIdeal) (hs : Supported P.val)
  (hQ : (4:ℝ)≤P.val.absNorm)
include hQ

theorem continuedMarkedLocal_first_analyticAt_x (x w z : ℂ)
    (hx : (1/2:ℝ)<x.re) (hz : (1/3:ℝ)≤z.re) :
    AnalyticAt ℂ (continuedMarkedLocal η u P hs · w z) x := by
  rw [funext fun x=>continuedMarkedLocal_eq_quotient η u P hs x w z <| selected_V_ne_zero P hQ z <| by linarith]
  exact ramifiedCorrection_first_analytic_x η u P hs hQ w z hz x hx |>.sub analyticAt_const |>.div_const

theorem continuedMarkedLocal_first_differentiable_w (x z : ℂ)
    (hx : (1/2:ℝ)≤x.re) (hz : (1/3:ℝ)≤z.re) :
    Differentiable ℂ (continuedMarkedLocal η u P hs x · z) := by
  rw [funext fun w=>continuedMarkedLocal_eq_quotient η u P hs x w z <| selected_V_ne_zero P hQ z <| by linarith]
  exact ramifiedCorrection_first_analytic_w η u P hs hQ x z hx hz |>.sub_const 1 |>.div_const _

section
variable (x w z : ℂ)

theorem continuedMarkedLocal_first_analyticAt_z
    (hx : (1/2:ℝ)≤x.re) (hz : (1/3:ℝ)<z.re) :
    AnalyticAt ℂ (continuedMarkedLocal η u P hs x w) z := by
  have ha : AnalyticAt ℂ (fun t=>(ramifiedCorrection η u P hs x w t-1)/(1-coordV P.val.absNorm t)) z :=
    ramifiedCorrection_first_analytic_z η u P hs hQ x w hx z hz |>.sub analyticAt_const |>.div
    (analyticAt_const.sub <| coordV_differentiable (P.val.absNorm:ℝ) (by linarith) |>.analyticAt z) <| selected_V_ne_zero P hQ z <| by linarith
  apply ha.congr
  filter_upwards [(Complex.isOpen_re_gt <| 1/3).mem_nhds hz] with t ht
  exact continuedMarkedLocal_eq_quotient η u P hs x w t (selected_V_ne_zero P hQ t <| by linarith) |>.symm

theorem continuedCompensatedLocal_first_differentiableAt_x
    (hx : (1/2:ℝ)<x.re) (hz : (1/3:ℝ)≤z.re) :
    DifferentiableAt ℂ (fun x=>continuedCompensatedLocal η u P hs x w z
      (star (idealCoeff η P.val)*(P.val.absNorm:ℂ)^x) <| (P.val.absNorm:ℂ)^(-w)) x := by
  have hQ0 : (0:ℝ)<P.val.absNorm := by linarith
  have hQc : (P.val.absNorm:ℂ)≠0 := by exact_mod_cast hQ0.ne'
  have hM := continuedMarkedLocal_first_analyticAt_x η u P hs hQ x w z hx hz |>.differentiableAt
  have hD := coordD_differentiable (P.val.absNorm:ℝ) hQ0 (idealCoeff η P.val) <| idealRowHom u.val P.val
  have hd := first_open_region_denominators (P.val.absNorm:ℝ) 0 (idealCoeff η P.val)
    (idealRowHom u.val P.val) x z hQ (by simp) (idealCoeff_norm_le_one η _)
    (idealRowHom_norm u.val _) hx.le hz |>.2.2
  unfold continuedCompensatedLocal ProbeLocal.compensatedReplacement
  fun_prop (disch := first | assumption | exact Or.inl hQc)

end

theorem continuedCompensatedLocal_first_differentiable_w (x z : ℂ)
    (hx : (1/2:ℝ)≤x.re) (hz : (1/3:ℝ)≤z.re) :
    Differentiable ℂ fun w=>continuedCompensatedLocal η u P hs x w z
      (star (idealCoeff η P.val)*(P.val.absNorm:ℂ)^x) <| (P.val.absNorm:ℂ)^(-w) := by
  have hQ0 : (0:ℝ)<P.val.absNorm := by linarith
  have hQc : (P.val.absNorm:ℂ)≠0 := by exact_mod_cast hQ0.ne'
  have hM := continuedMarkedLocal_first_differentiable_w η u P hs hQ x z hx hz
  have hW := coordW_differentiable (P.val.absNorm:ℝ) hQ0 <| idealRowHom u.val P.val
  have hq :=
    differentiable_id.neg.const_cpow <| Or.inl hQc
  unfold continuedCompensatedLocal ProbeLocal.compensatedReplacement
  fun_prop

theorem continuedCompensatedLocal_first_differentiableAt_z (x w z : ℂ)
    (hx : (1/2:ℝ)≤x.re) (hz : (1/3:ℝ)<z.re) :
    DifferentiableAt ℂ (fun z=>continuedCompensatedLocal η u P hs x w z
      (star (idealCoeff η P.val)*(P.val.absNorm:ℂ)^x) <| (P.val.absNorm:ℂ)^(-w)) z := by
  have hQ0 : (0:ℝ)<P.val.absNorm := by linarith
  have hM := continuedMarkedLocal_first_analyticAt_z η u P hs hQ x w z hx hz |>.differentiableAt
  have hV := coordV_differentiable (P.val.absNorm:ℝ) hQ0
  unfold continuedCompensatedLocal ProbeLocal.compensatedReplacement
  fun_prop

end
open scoped Classical
open HeckeFamily HeckeInverseAmplification ProbePhysical ProbeEuler CanonicalQuadraticSieve
open CanonicalRowCompletion

lemma compensatedReplacement_crude (V W D M B q : ℂ) (A E : ℝ)
    (hA : 0≤A) (hE : 0≤E) (hV : ‖V‖≤1) (hW : ‖W‖≤A)
    (hD : ‖D‖≤1/2) (hM : ‖M‖≤388) (hB : ‖B‖≤E) (hq : ‖q‖≤A) :
    ‖ProbeLocal.compensatedReplacement V W D M B q‖≤
      2*((E+A)*2*(1+A)*388+A*(1+A)) := by
  have h1V : ‖1-V‖≤2 := by have h := norm_sub_le (1:ℂ) V;rw [norm_one] at h;linarith
  have h1W : ‖1-W‖≤1+A := by have h := norm_sub_le (1:ℂ) W;rw [norm_one] at h;linarith
  have h1VW : ‖1-V*W‖≤1+A := by
    apply norm_sub_le (1:ℂ) (V*W) |>.trans
    rw [norm_one,norm_mul]
    have hm := mul_le_mul hV hW (norm_nonneg _) (by norm_num) |>.trans_eq <| one_mul A
    linarith
  have hi := ProbeLocal.inv_one_sub_norm_le_two D hD
  unfold ProbeLocal.compensatedReplacement
  rw [div_eq_mul_inv,norm_mul]
  calc
    _ ≤ (‖B-q‖*‖1-V‖*‖1-W‖*‖M‖+‖q‖*‖1-V*W‖)*2 := by
      apply mul_le_mul _ hi (norm_nonneg _) <| by positivity
      simpa using norm_sub_le ((B-q)*(1-V)*(1-W)*M) <| q*(1-V*W)
    _ ≤ ((E+A)*2*(1+A)*388+A*(1+A))*2 := by
      have hbq := norm_sub_le B q |>.trans <| add_le_add hB hq
      gcongr
    _ = _ := by ring

def selectedFirstBound (Q R : ℝ) : ℝ :=
  2*((Q^R+Q ^ᵣ (1/100))*2*(1+Q ^ᵣ (1/100))*388+Q ^ᵣ (1/100)*(1+Q ^ᵣ (1/100)))

lemma selectedFirstBound_nonneg (Q R : ℝ) (hQ : 0≤Q) : 0≤selectedFirstBound Q R := by
  unfold selectedFirstBound
  positivity

theorem continuedCompensatedLocal_first_bound (η : Character) (u : FreeRow) (P : PrimeIdeal)
    (hs : Supported P.val) (hQ : (4:ℝ)≤P.val.absNorm) (R : ℝ) (x w z : ℂ)
    (hx : (51/100:ℝ)≤x.re) (hxR : x.re≤R) (hw : -(1/100:ℝ)≤w.re)
    (hz : (17/50:ℝ)≤z.re) (hxw : 1≤x.re+w.re) :
    ‖continuedCompensatedLocal η u P hs x w z
      (star (idealCoeff η P.val)*(P.val.absNorm:ℂ)^x) <| (P.val.absNorm:ℂ)^(-w)‖≤
        selectedFirstBound P.val.absNorm R := by
  have hQ0 : (0:ℝ)<P.val.absNorm := by linarith
  have hQ1 : (1:ℝ)≤P.val.absNorm := by linarith
  have hV := first_region_V_half _ hQ z hz
  have hD : ‖coordD P.val.absNorm (idealCoeff η P.val) (idealRowHom u.val P.val) x‖≤1/2 :=
    coordD_norm_le _ hQ0 _ _ x (idealCoeff_norm_le_one η _) (idealRowHom_norm u.val _) |>.trans
      <| rpow_le_half _ _ hQ <| by linarith
  have hM : ‖continuedMarkedLocal η u P hs x w z‖≤388 := by
    rw [continuedMarkedLocal_eq_quotient η u P hs x w z
      <| ProbeLocal.one_sub_ne_zero_of_norm_le_half _ hV,div_eq_mul_inv,norm_mul]
    have hH := ramifiedCorrection_first_bound η u P hs hQ x w z hx hw hz hxw
    have hn : ‖ramifiedCorrection η u P hs x w z-1‖≤194 := by
      have h := norm_sub_le (ramifiedCorrection η u P hs x w z) (1:ℂ)
      rw [norm_one] at h
      linarith
    exact mul_le_mul hn (ProbeLocal.inv_one_sub_norm_le_two _ hV) (norm_nonneg _) (by norm_num) |>.trans <| by norm_num
  have hW : ‖coordW P.val.absNorm (idealRowHom u.val P.val) w‖≤(P.val.absNorm:ℝ) ^ᵣ (1/100) :=
    coordW_norm_le _ hQ0 _ w (idealRowHom_norm u.val _) |>.trans
      <| Real.rpow_le_rpow_of_exponent_le hQ1 <| by linarith
  have hq : ‖(P.val.absNorm:ℂ)^(-w)‖≤(P.val.absNorm:ℝ) ^ᵣ (1/100) := by
    rw [show (P.val.absNorm:ℂ)=((P.val.absNorm:ℝ):ℂ) from by simp,
      Complex.norm_cpow_eq_rpow_re_of_pos hQ0,Complex.neg_re]
    exact Real.rpow_le_rpow_of_exponent_le hQ1 <| by linarith
  exact compensatedReplacement_crude _ _ _ _ _ _ _ _ (by positivity) (by positivity)
    (hV.trans <| by norm_num) hW hD hM (by
      rw [norm_mul,norm_star]
      apply mul_le_of_le_one_left (norm_nonneg _) (idealCoeff_norm_le_one η _) |>.trans
      rw [show (P.val.absNorm:ℂ)=((P.val.absNorm:ℝ):ℂ) from by simp,
        Complex.norm_cpow_eq_rpow_re_of_pos hQ0]
      exact Real.rpow_le_rpow_of_exponent_le hQ1 hxR) hq

end OAI.SevenEighths.ProbeHighRowFamily
