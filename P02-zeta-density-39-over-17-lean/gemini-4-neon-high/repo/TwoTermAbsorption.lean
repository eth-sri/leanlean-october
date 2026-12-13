module
public import TwoTermScaleInequalities

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace Montgomery.RationalMoment

theorem scalar_absorption_core {N L T V R E S Q Λ A B c k extra : ℝ}
    (hN : 0 < N) (hL : 0 < L) (hT : 0 < T) (hV : 0 < V)
    (hS : 0 < S) (hSR : S ≤ R) (hQ : 1 ≤ Q) (hΛ : 1 ≤ Λ)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hE : 0 ≤ E) (hc : 0 ≤ c) (hk : 0 ≤ k)
    (hesq : N^8*T^2*R*E ≤ c*B*Λ*(Q*S*R^2*V^6)^2)
    (hextra : extra ≤ k*(Q*S*R^2*V^6))
    (hcubic : R^3*V^6 ≤ A*Λ*((N*L)^3+(N^4*T^2/L)*R*Real.sqrt R+
      N^4*T*Real.sqrt R*Real.sqrt E+N^4*L*R^2+extra))
    (h1 : (N*L)^3 ≤ Q*S^3*V^6)
    (h2 : (N^4*T^2/L)^2 ≤ Q^2*S^3*V^12)
    (h5 : N^4*L ≤ Q*S*V^6) :
    R ≤ A*((4+k)+c*B)*Λ^2*Q*S := by
  have hR : 0 < R := hS.trans_le hSR
  have hq : 0 ≤ Q := by linarith
  have hl : 0 ≤ Λ := by linarith
  let Y := Q*S*R^2*V^6
  have hy : 0 ≤ Y := by dsimp [Y]; positivity
  have hr2 : S^2 ≤ R^2 := pow_le_pow_left₀ hS.le hSR 2
  have hr3 : S^3 ≤ S*R^2 := by nlinarith only [mul_le_mul_of_nonneg_left hr2 hS.le]
  have hb1 : (N*L)^3 ≤ Y := by
    calc _ ≤ Q*S^3*V^6 := h1
      _ ≤ Q*(S*R^2)*V^6 := by gcongr
      _ = Y := by dsimp [Y]; ring
  have hb2 : (N^4*T^2/L)*R*Real.sqrt R ≤ Y := by
    apply (sq_le_sq₀ (by positivity) hy).mp
    calc _ = (N^4*T^2/L)^2*R^3 := by rw [mul_pow,mul_pow,Real.sq_sqrt hR.le]; ring
      _ ≤ (Q^2*S^3*V^12)*R^3 := mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = (Q^2*S^2*V^12*R^3)*S := by ring
      _ ≤ (Q^2*S^2*V^12*R^3)*R := mul_le_mul_of_nonneg_left hSR (by positivity)
      _ = Y^2 := by dsimp [Y]; ring
  have hb5 : N^4*L*R^2 ≤ Y := by
    have hh := mul_le_mul_of_nonneg_right h5 (sq_nonneg R)
    convert hh using 1; dsimp [Y]; ring
  have hbE : N^4*T*Real.sqrt R*Real.sqrt E ≤ (1+c*B)*Λ*Y := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    have hesq' : (N^4*T*Real.sqrt R*Real.sqrt E)^2 ≤ c*B*Λ*Y^2 := by
      calc _ = N^8*T^2*R*E := by
            rw [mul_pow,mul_pow,mul_pow,Real.sq_sqrt hR.le,Real.sq_sqrt hE]; ring
        _ ≤ c*B*Λ*Y^2 := hesq
    have hcoef : c*B*Λ ≤ ((1+c*B)*Λ)^2 := by
      have hh : c*B ≤ (1+c*B)^2 := by nlinarith [sq_nonneg (c*B)]
      have hh' : Λ ≤ Λ^2 := by nlinarith
      calc _ ≤ (1+c*B)^2*Λ := mul_le_mul_of_nonneg_right hh hl
        _ ≤ (1+c*B)^2*Λ^2 := mul_le_mul_of_nonneg_left hh' (by positivity)
        _ = _ := by ring
    exact hesq'.trans (by nlinarith only [mul_le_mul_of_nonneg_right hcoef (sq_nonneg Y)])
  have hsum : (N*L)^3+(N^4*T^2/L)*R*Real.sqrt R+
      N^4*T*Real.sqrt R*Real.sqrt E+N^4*L*R^2+extra ≤ ((4+k)+c*B)*Λ*Y := by
    have hyl : Y ≤ Λ*Y := le_mul_of_one_le_left hy hΛ
    have hkl : k*Y ≤ k*(Λ*Y) := mul_le_mul_of_nonneg_left hyl hk
    nlinarith only [hb1,hb2,hbE,hb5,hextra,hyl,hkl]
  have hh : R*(R^2*V^6) ≤ (A*((4+k)+c*B)*Λ^2*Q*S)*(R^2*V^6) := by
    calc _ = R^3*V^6 := by ring
      _ ≤ A*Λ*((N*L)^3+(N^4*T^2/L)*R*Real.sqrt R+
          N^4*T*Real.sqrt R*Real.sqrt E+N^4*L*R^2+extra) := hcubic
      _ ≤ A*Λ*(((4+k)+c*B)*Λ*Y) := mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = _ := by dsimp [Y]; ring
  exact le_of_mul_le_mul_right hh (by positivity)

theorem two_term_scalar_absorption {N L T V R E S Q Λ A B : ℝ}
    (hN : 0 < N) (hL : 0 < L) (hT : 0 < T) (hV : 0 < V)
    (hS : 0 < S) (hSR : S ≤ R) (hQ : 1 ≤ Q) (hΛ : 1 ≤ Λ)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hE : 0 ≤ E)
    (henergy : E ≤ B*Λ*(N^4*R/V^4+N*R^3/V^2))
    (hcubic : R^3*V^6 ≤ A*Λ*((N*L)^3+(N^4*T^2/L)*R*Real.sqrt R+
      N^4*T*Real.sqrt R*Real.sqrt E+N^4*L*R^2))
    (h1 : (N*L)^3 ≤ Q*S^3*V^6)
    (h2 : (N^4*T^2/L)^2 ≤ Q^2*S^3*V^12)
    (h3 : N^12*T^2 ≤ Q^2*S^4*V^16)
    (h4 : N^9*T^2 ≤ Q^2*S^2*V^14)
    (h5 : N^4*L ≤ Q*S*V^6) :
    R ≤ A*(4+2*B)*Λ^2*Q*S := by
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
  have hesq : N^8*T^2*R*E ≤ 2*B*Λ*(Q*S*R^2*V^6)^2 := by
    calc _ ≤ N^8*T^2*R*(B*Λ*(N^4*R/V^4+N*R^3/V^2)) := by gcongr
      _ = B*Λ*(N^12*T^2*R^2/V^4+N^9*T^2*R^4/V^2) := by ring
      _ ≤ B*Λ*(2*(Q^2*S^2*R^4*V^12)) := by gcongr; linarith only [he3,he4]
      _ = _ := by ring
  simpa using scalar_absorption_core (c := 2) (k := 0) (extra := 0)
    hN hL hT hV hS hSR hQ hΛ hA hB hE (by norm_num) le_rfl hesq (by norm_num)
    (by simpa using hcubic) h1 h2 h5

end Montgomery.RationalMoment
