module
public import AdjacentWindow
public import TwoTermAbsorption

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace Montgomery.RationalMoment

theorem adjacent_energy_sq_bound {N T V R E S Q Λ B : ℝ}
    (hN : 0 < N) (hT : 0 < T) (hV : 0 < V)
    (hS : 0 < S) (hSR : S ≤ R) (hQ : 1 ≤ Q) (hΛ : 1 ≤ Λ)
    (hB : 0 ≤ B)
    (henergy : E ≤ B*Λ*(N^4*R/V^4+(N*R^3+T*R^((5:ℝ)/2)+N*T^((1:ℝ)/4)*R^((31:ℝ)/12))/V^2))
    (h3 : N^12*T^2 ≤ Q^2*S^4*V^16)
    (h4 : N^9*T^2 ≤ Q^2*S^2*V^14)
    (h6 : N^8*T^3 ≤ Q^2*S^((5:ℝ)/2)*V^14)
    (h7 : N^9*T^((9:ℝ)/4) ≤ Q^2*S^((29:ℝ)/12)*V^14) :
    N^8*T^2*R*E ≤ 4*B*Λ*(Q*S*R^2*V^6)^2 := by
  have hR : 0 < R := hS.trans_le hSR
  have hq : 0 ≤ Q := by linarith
  have hl : 0 ≤ Λ := by linarith
  have hr2 : S^2 ≤ R^2 := pow_le_pow_left₀ hS.le hSR 2
  have he3 : N^12*T^2*R^2/V^4 ≤ Q^2*S^2*R^4*V^12 := by
    calc _ ≤ (Q^2*S^4*V^16)*R^2/V^4 := by gcongr
      _ = (Q^2*S^2*R^2*V^12)*S^2 := by field_simp
      _ ≤ (Q^2*S^2*R^2*V^12)*R^2 := mul_le_mul_of_nonneg_left hr2 (by positivity)
      _ = _ := by ring
  have he4 : N^9*T^2*R^4/V^2 ≤ Q^2*S^2*R^4*V^12 := by
    calc _ ≤ (Q^2*S^2*V^14)*R^4/V^2 := by gcongr
      _ = _ := by field_simp
  have hrpow (X p d : ℝ) (hd : 0 ≤ d) (hpd : p + d = 4) (hX : X ≤ Q^2*S^(2+d)*V^14) :
      X*R^p/V^2 ≤ Q^2*S^2*R^4*V^12 := by
    have hs : S^(2+d) = S^2*S^d := by
      rw [Real.rpow_add hS, show S^(2:ℝ) = S^2 by norm_cast]
    have hr : R^p*R^d = R^4 := by rw [← Real.rpow_add hR, hpd]; norm_cast
    calc _ ≤ (Q^2*S^(2+d)*V^14)*R^p/V^2 := by gcongr
      _ = (Q^2*S^2*R^p*V^12)*S^d := by rw [hs]; field_simp
      _ ≤ (Q^2*S^2*R^p*V^12)*R^d :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hS.le hSR hd) (by positivity)
      _ = _ := by rw [show (Q^2*S^2*R^p*V^12)*R^d = Q^2*S^2*(R^p*R^d)*V^12 by ring, hr]
  have he6 : N^8*T^3*R^((7:ℝ)/2)/V^2 ≤ Q^2*S^2*R^4*V^12 :=
    hrpow (N^8*T^3) ((7:ℝ)/2) ((1:ℝ)/2) (by norm_num) (by norm_num) (by norm_num; exact h6)
  have he7 : N^9*T^((9:ℝ)/4)*R^((43:ℝ)/12)/V^2 ≤ Q^2*S^2*R^4*V^12 :=
    hrpow (N^9*T^((9:ℝ)/4)) ((43:ℝ)/12) ((5:ℝ)/12) (by norm_num) (by norm_num) (by norm_num; exact h7)
  calc
    _ ≤ N^8*T^2*R*(B*Λ*(N^4*R/V^4+(N*R^3+T*R^((5:ℝ)/2)+N*T^((1:ℝ)/4)*R^((31:ℝ)/12))/V^2)) := by gcongr
    _ = B*Λ*(N^12*T^2*R^2/V^4+N^9*T^2*R^4/V^2+
        N^8*T^3*R^((7:ℝ)/2)/V^2+N^9*T^((9:ℝ)/4)*R^((43:ℝ)/12)/V^2) := by
      have hr5 : R^((5:ℝ)/2)*R=R^((7:ℝ)/2) := by
        nth_rw 2 [← Real.rpow_one R]; rw [← Real.rpow_add hR]; norm_num
      have hr31 : R^((31:ℝ)/12)*R=R^((43:ℝ)/12) := by
        nth_rw 2 [← Real.rpow_one R]; rw [← Real.rpow_add hR]; norm_num
      have ht9 : T^2*T^((1:ℝ)/4)=T^((9:ℝ)/4) := by
        rw [← Real.rpow_natCast T 2,← Real.rpow_add hT]; norm_num
      rw [mul_add,mul_add,mul_add]; ring_nf; simp only [← hr5,← hr31,← ht9]; ring
    _ ≤ B*Λ*(4*(Q^2*S^2*R^4*V^12)) := by gcongr; linarith only [he3,he4,he6,he7]
    _ = _ := by ring

theorem adjacent_scalar_absorption {N L T V R E S Q Λ A B : ℝ}
    (hN : 0 < N) (hL : 0 < L) (hT : 0 < T) (hV : 0 < V)
    (hS : 0 < S) (hSR : S ≤ R) (hQ : 1 ≤ Q) (hΛ : 1 ≤ Λ)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hE : 0 ≤ E)
    (henergy : E ≤ B*Λ*(N^4*R/V^4+(N*R^3+T*R^((5:ℝ)/2)+N*T^((1:ℝ)/4)*R^((31:ℝ)/12))/V^2))
    (hcubic : R^3*V^6 ≤ A*Λ*((N*L)^3+(N^4*T^2/L)*R*Real.sqrt R+
      N^4*T*Real.sqrt R*Real.sqrt E+N^4*L*R^2))
    (h1 : (N*L)^3 ≤ Q*S^3*V^6)
    (h2 : (N^4*T^2/L)^2 ≤ Q^2*S^3*V^12)
    (h3 : N^12*T^2 ≤ Q^2*S^4*V^16)
    (h4 : N^9*T^2 ≤ Q^2*S^2*V^14)
    (h5 : N^4*L ≤ Q*S*V^6)
    (h6 : N^8*T^3 ≤ Q^2*S^((5:ℝ)/2)*V^14)
    (h7 : N^9*T^((9:ℝ)/4) ≤ Q^2*S^((29:ℝ)/12)*V^14) :
    R ≤ A*(4+4*B)*Λ^2*Q*S := by
  simpa using scalar_absorption_core (c := 4) (k := 0) (extra := 0)
    hN hL hT hV hS hSR hQ hΛ hA hB hE (by norm_num) le_rfl
    (adjacent_energy_sq_bound hN hT hV hS hSR hQ hΛ hB henergy h3 h4 h6 h7)
    (by norm_num) (by simpa using hcubic) h1 h2 h5

end Montgomery.RationalMoment
