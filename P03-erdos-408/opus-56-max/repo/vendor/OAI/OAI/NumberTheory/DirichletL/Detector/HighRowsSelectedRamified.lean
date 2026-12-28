module

public import OAI.NumberTheory.DirichletL.Detector.HighRowsSelectedBound

@[expose] public noncomputable section

namespace OAI.SevenEighths.ProbeEuler

open ConcretePrimeRowBridge

local notation "O" => ActualEisensteinCubic.O

variable (p : O) (hp : Prime p) [(Ideal.span {p}:Ideal O).IsMaximal]
  (hg : goodLambda∉Ideal.span {p}) (hc : ringChar (O ⧸ Ideal.span {p})≠2)

variable (eta a rho x w z : ℂ)

section
variable (j : ℕ)

def ramifiedSelected  :=
  star eta* Ideal.absNorm (Ideal.span {p}) ^x*(1-coordV (Ideal.absNorm (Ideal.span {p})) z)*
    rowClosedMarked p hp hg eta a (Ideal.absNorm (Ideal.span {p}) ^(-x))
      (Ideal.absNorm (Ideal.span {p}) ^(-w)) (coordV (Ideal.absNorm (Ideal.span {p})) z) rho j -
    Ideal.absNorm (Ideal.span {p}) ^(-w)*ramifiedClosed p hp hg eta a rho x w z j

lemma ramifiedSelected_eq_replacement :
    ramifiedSelected p hp hg eta a rho x w z j =
      ProbeLocal.compensatedReplacement (coordV (Ideal.absNorm (Ideal.span {p})) z) 0 0
        (rowClosedMarked p hp hg eta a (Ideal.absNorm (Ideal.span {p}) ^(-x))
          (Ideal.absNorm (Ideal.span {p}) ^(-w)) (coordV (Ideal.absNorm (Ideal.span {p})) z) rho j)
        (star eta* Ideal.absNorm (Ideal.span {p}) ^x) (Ideal.absNorm (Ideal.span {p}) ^(-w)) := by
  rw [ProbeLocal.continued_ramified_compensation]
  simp only [ramifiedSelected,ramifiedClosed,ProbeLocal.continuedCorrection,mul_zero,sub_zero,mul_one,div_one]

end

include hc in
theorem ramifiedSelected_bound
    (hQ : (4:ℝ)≤Ideal.absNorm (Ideal.span {p}))
    (heta : ‖eta‖≤1) (ha : ‖a‖≤1) (hρ : rho^6=1)
    (hx : 7/8 ≤x.re) (hw : 1/2 ≤w.re) (hz : 17/50 ≤z.re) (j) (hj : j<6) :
    ‖ramifiedSelected p hp hg eta a rho x w z j‖≤385* Ideal.absNorm (Ideal.span {p}) ^ max (1-w.re) 0 := by
  let Q : ℝ := Ideal.absNorm (Ideal.span {p})
  let B : ℝ := max (1-w.re) 0
  have hQ0 : 0<Q := by positivity
  have hB0 : 0≤B := le_max_right _ _
  have hM := show ‖rowClosedMarked p hp hg eta a ((Ideal.absNorm (Ideal.span {p}):ℂ)^(-x)) ((Ideal.absNorm (Ideal.span {p}):ℂ)^(-w)) (coordV (Ideal.absNorm (Ideal.span {p})) z) rho j‖≤128*(Ideal.absNorm (Ideal.span {p}):ℝ)^(-x.re+max (1-w.re) 0) by
      have hpow : 0≤(Ideal.absNorm (Ideal.span {p}):ℝ)^(-x.re+max (1-w.re) 0) := by positivity
      have h02 := rowBaseFinite_selected_bound p hp hg hc eta a rho x w z hQ heta ha hρ hx hw hz j 0 2 hj (by omega)
      have h10 := rowBaseFinite_selected_bound p hp hg hc eta a rho x w z hQ heta ha hρ hx hw hz j 1 0 hj (by omega)
      have h01 := rowBaseFinite_selected_bound p hp hg hc eta a rho x w z hQ heta ha hρ hx hw hz j 0 1 hj (by omega)
      have h11 := rowBaseFinite_selected_bound p hp hg hc eta a rho x w z hQ heta ha hρ hx hw hz j 1 1 hj (by omega)
      have hr := ProbeLocal.inv_one_sub_norm_le_two _ (first_region_R_half _ hQ a x z ha (by linarith) hz)
      simp only [Complex.ofReal_natCast] at hr
      unfold rowClosedMarked
      rw [div_eq_mul_inv,norm_mul]
      apply (mul_le_mul_of_nonneg_right
        ((norm_add_le _ _).trans (add_le_add
          ((norm_add_le _ _).trans (add_le_add
            ((norm_add_le _ _).trans (add_le_add h02 h10)) h01)) h11)) (norm_nonneg _)).trans
      nlinarith
  have hH := ramifiedClosed_first_region_bound p hp hg hc eta a rho x w z hQ heta ha hρ
    (by linarith) (by linarith) hz (by linarith) j hj
  have hV := first_region_V_half _ hQ z hz
  have h1V : ‖1-coordV (Ideal.absNorm (Ideal.span {p})) z‖≤3/2 := by
    have hh := norm_sub_le 1 (coordV (Ideal.absNorm (Ideal.span {p})) z)
    simp only [norm_one] at hh
    linarith
  have hphase : ‖star eta*(Ideal.absNorm (Ideal.span {p}):ℂ)^x‖≤Q^x.re := by
    change ‖star eta*(Q:ℂ)^x‖≤Q^x.re
    rw [norm_mul,norm_star,Complex.norm_cpow_eq_rpow_re_of_pos hQ0]
    exact mul_le_of_le_one_left (Real.rpow_nonneg hQ0.le _) heta
  have hq : ‖(Ideal.absNorm (Ideal.span {p}):ℂ)^(-w)‖≤Q^B := by
    change ‖(Q:ℂ)^(-w)‖≤Q^B
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hQ0,Complex.neg_re]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by grind)
  have he : Q^x.re*Q^(-x.re+B)=Q^B := by rw [←Real.rpow_add hQ0];simp
  unfold ramifiedSelected
  apply (norm_sub_le _ _).trans
  simp only [norm_mul] at hphase ⊢
  calc
    _ ≤ Q^x.re*(3/2) *(128*Q^(-x.re+B))+Q^B*193 := by
      gcongr
    _ = 385*Q^B := by grind
