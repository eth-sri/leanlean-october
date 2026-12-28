module

public import OAI.NumberTheory.DirichletL.Detector.HighRowsCentralRamified

public section

namespace OAI.SevenEighths.ProbeEuler

open ConcretePrimeRowBridge

local notation "O" => ActualEisensteinCubic.O

variable (p : O) (hp : Prime p) [(Ideal.span {p}:Ideal O).IsMaximal] (hg : goodLambda∉Ideal.span {p})

lemma ramifiedStrictSelected_from_entry (eta a rho x w z) (j) (b)
    (hQ : (4:ℝ)≤Ideal.absNorm (Ideal.span {p})) (heta : ‖eta‖≤1) (ha : ‖a‖≤1)
    (hx : 51/100 ≤x.re) (hz : 17/50 ≤z.re)
    (ht : ‖sourceRowTerm p hp hg eta a rho x w z j 1 0 1 0‖≤
      2* Ideal.absNorm (Ideal.span {p}) ^b) :
    ‖ramifiedStrictSelected p hp hg eta a rho x w z j‖≤
      6* Ideal.absNorm (Ideal.span {p}) ^(x.re+b) := by
  let Q : ℝ := Ideal.absNorm (Ideal.span {p})
  have hQ0 : 0<Q := by positivity
  rw [sourceRowTerm_pos p hp hg eta a rho x w z j 1 0 1 0 (by omega)] at ht
  have hr := ProbeLocal.inv_one_sub_norm_le_two _ (first_region_R_half _ hQ a x z ha hx hz)
  simp only [Complex.ofReal_natCast] at hr
  have hv := first_region_V_half _ hQ z hz
  have hs := norm_sub_le 1 (coordV Q z)
  rw [norm_one] at hs
  have h1V : ‖1-coordV Q z‖≤3/2 := by linarith
  have hphase : ‖star eta* Ideal.absNorm (Ideal.span {p}) ^x‖≤Q^x.re := by
    rw [norm_mul,norm_star,←Complex.ofReal_natCast,Complex.norm_cpow_eq_rpow_re_of_pos hQ0]
    exact mul_le_of_le_one_left (Real.rpow_nonneg hQ0.le _) heta
  unfold ramifiedStrictSelected
  rw [div_eq_mul_inv]
  simp only [norm_mul] at hphase ⊢
  calc
    _≤ Q^x.re*(3/2) *(2*Q^b *2) := by gcongr
    _=6*Q^(x.re+b) := by rw [Real.rpow_add hQ0];ring
